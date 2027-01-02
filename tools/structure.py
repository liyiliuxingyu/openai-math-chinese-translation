"""Check a parallel LaTeX tree (paper.tex or main.tex -> main.tex).

Python 3.11+. This checks structure, not translation quality or proof validity.
Supports inline thebibliography (0128, 0129, 0132) and plain, abbrv, amsplain, abbrvnat, plainnat, alpha and alphaurl BibTeX (0130–0131, 0133–0135).
For the latter, archive main.bbl from the original and append Chinese titles
to its entries in references.tex. CI should regenerate the bbl independently.
Source and translation must keep the same blank-line paragraph boundaries.
"""
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import sys

ENV = re.compile(r"\\(begin|end)\{([^}]+)\}")
LABEL = re.compile(r"\\label\{([^}]+)\}")
REF = re.compile(r"\\(ref|eqref|pageref|autoref|cref|Cref)\*?\{([^}]+)\}")
CITE = re.compile(r"\\(cite\w*)\s*(?:\[([^]]*)\])?\s*\{([^}]+)\}")
INPUT = re.compile(r"\\(?:input|include)\{([^}]+)\}")
BIB = re.compile(r"\\bibitem(?:\[[^]]*\])?\{([^}]+)\}")
TITLE = re.compile(r"(?m)^译名《([^》\n]+)》。[^\\$\n]*$")
HAN = re.compile("[\u3400-\u9fff]")
MATH = re.compile(
    r"(?<!\\)\\\[.*?\\\]|(?<!\\)\\\(.*?\\\)|\$\$.*?\$\$|(?<!\\)\$.*?(?<!\\)\$|"
    r"\\begin\{(equation\*?|align\*?|alignat\*?|gather\*?|multline\*?|displaymath)\}.*?\\end\{\1\}", re.S)
COMMAND = re.compile(
    r"\\(?:(?:sub)*section|paragraph|subparagraph|appendix|caption|item|footnote(?:mark|text)?|"
    r"maketitle|nonumber|notag|multicolumn|hline)\b\*?"
    r"|\\(?:input|include|url|href|tag|bibitem|includegraphics|setcounter|addtocounter)"
    r"\*?(?:\[[^]]*\])?\{[^}]*\}")
NOTE = re.compile(r"\\(?:text|hbox)\s*\{")
TIKZ = re.compile(r"\\begin\{tikzpicture\}.*?\\end\{tikzpicture\}", re.S)
PICTURE = re.compile(
    r"(?:\\setlength\{\\unitlength\}\{[^}]+\}\s*)?\\begin\{picture\}.*?\\end\{picture\}", re.S)
NODE = re.compile(r"(\\node(?:\[[^\]]*\])?\s*(?:\([^\)]*\)\s*)?(?:at\s*\([^)]*\)\s*)?)\{(.*?)\};(?!\\\\)", re.S)
MARKER = r"\begin{document}"


# Whole pseudocode listings, including labels, comments and indentation.
# Pin the reviewed English/Chinese pairs separately from the TeX math checks.
REVIEWED_LISTINGS = {
    # 180 09-conditional-floor-verification.tex
    ("907ad968181917a3212bbb83046cbdcd271fb8ad3071d7b90ecd291690f3e312",
     "7df84a69269697f06229d905c715a72ab3235d589cb9c8efa92d0dec2680b73a"),
    # 180 09-conditional-floor-verification.tex
    ("0d3d5c1d0913af5a57bd1085cdb52d81dc287561f99939ac38fb07ed63614f46",
     "a56f3d58c76df28e86950ced3b19225e3413be16aaec400870cfb83daa32dccc"),
    # 180 09-conditional-floor-verification.tex
    ("a6539702d0c37d48cc8bb1ba10f4e7cb6b5fa8abf63840043a4b430799f62448",
     "a1fd6d059ec030ce5b490d0760b96f793005c820737f932bdef4ed9848e496da"),
    # 181 certificates.tex
    ("f711ab72f12aea040828877bada287ef1d0071d40190767aa9828aee357672b6",
     "39f4199be37987cb73e0136c0f3c69afed275d357cd1dbc11fffd080d398f6f4"),
}


def read(path):
    data = path.read_bytes()
    body = re.sub(r"(?<!\\)%[^\n]*", "", data.decode("utf-8-sig").replace("\r\n", "\n"))
    return body, hashlib.sha256(data).hexdigest()


def tokens(s):
    # Preserve command boundaries: \alpha x and \alphax are distinct.
    return tuple(re.findall(r"\\[a-zA-Z]+|\\.|[^\s]", s))


def math_tokens(s):
    # Strip prose only, retaining embedded variables, numbers and symbols.
    parts = []
    while m := NOTE.search(s):
        parts.append(s[:m.start()])
        start, depth = m.end(), 1
        for j in range(start, len(s)):
            if s[j-1] != "\\":
                depth += int(s[j] == "{") - int(s[j] == "}")
            if depth == 0:
                break
        if depth:
            raise ValueError("unclosed math annotation")
        note = s[start:j]
        # "a unit" is prose in a local equation. Preserve standalone a
        # and every variable inside inline math (including $a$).
        # 0255–0257. The WL checks separately enforce the full bilingual conditions.
        if note.strip() in {r"for a horizontal in row \(i\) at type \(t\)",
                            r"for a vertical on \(\ell=tu\)", "is a vector space",
                            r"on a horizontal edge in row $i$ at type $t$",
                            r"on a vertical edge of link $\ell=tu$",
                            r"when $B$ is a square in row $i$ on link $\ell$.",
                            r"for a horizontal edge in row $i$ at type $t$",
                            r"for a vertical edge on $\ell=tu$"}:
            note = note.replace(" a ", " ", 1)
        if note.strip() in {"a unit", "a local unit", "a scalar", "a primitive prime order", "a larger rational",
                            "is a clean singleton at position", "projected to a singleton",
                            "on a NO input", "is a feedback vertex set of",
                            "is a frame", "a group slack"}:
            note = note.replace("a ", "", 1)
        if note.strip() in {"$U$-prover:", "$O$-prover:"}:
            note = note.replace("-prover:", "")
        note = note.replace(r"\'etale","étale")
        for token in re.findall(r"\$[^$]*\$|\\[a-zA-Z]+|[A-Za-z]+|\d+|[+\-<>=_^]", note):
            if token.isalpha() and len(token) > 1:
                continue
            parts.append(" " + token + " ")
        s = s[j+1:]
    parts.append(s)
    return tokens(re.sub(r"\.(?=\s*\\(?:end\{|]))", "", "".join(parts)))


def citations(s):
    for cmd, note, keys in CITE.findall(s):
        note = re.sub(r"\\stacksTag\{[^}]+\}|\\S(?=\d)", "", note)
        # The Fujino preprint date changes order in Chinese. Normalize
        # only this exact date and key, retaining all location numbers.
        if keys == "FujinoVanishing":
            note = note.replace("2023 年 10 月 9 日", "9 October 2023")
        if keys == "Friedgut1998" and note == "作者手稿（1998 年 2 月 3 日）中的定理~1.1":
            note = "Theorem~1.1 in the February 3, 1998 author manuscript"
        loc = tuple(re.findall(r"\d+(?:\.\d+)*[a-z]?|\([ivxlcdm]+\)|--|(?<![A-Za-z])(?:[IVXLCDM]+|[A-Z])(?![A-Za-z])", note))
        yield cmd, loc, tuple(k.strip() for k in keys.split(","))


def table_signature(body):
    """Check each tabular cell, so moving a minus sign or a reference fails."""
    rows = []
    for line in re.split(r"\\\\", body):
        row = []
        for cell in re.split(r"(?<!\\)&", line):
            row.append((
                tuple(sorted(math_tokens(m.group()) for m in MATH.finditer(cell))),
                tuple(REF.findall(cell)), tuple(citations(cell)),
                tuple(re.findall(r"\\(?:toprule|midrule|bottomrule|hline|multicolumn)\b", cell)),
            ))
        rows.append(tuple(row))
    return tuple(rows)


def doubled_comparison(s):
    # A comparison word followed by a leading inequality can signal that two
    # bounds were transposed even if the list of math tokens did not change.
    return bool(re.search(r"(?:超过|最多|小于|大于|至少|至多|低于|高于)\s*"
                          r"(?:\\\(|\$)\s*(?:[<>]|\\(?:leq?|geq?|lt|gt)\b)", s))


def guard_hellinger(src, tr):
    """0236 has bare coefficient vectors, unmarked table integers and five routines."""
    errors = []
    if r"\label{app:scalar}" in src:
        pattern = re.compile(r"\\noindent\\textbf\{[0-9]+:\}.*?\\par\b", re.S)
        old, new = pattern.findall(src), pattern.findall(tr)
        if len(old) != 17 or old != new:
            errors.append("profile vector or endpoint changed")
        routines = re.compile(r"\\begin\{verbatim\}.*?\\end\{verbatim\}", re.S)
        a, b = routines.findall(src), routines.findall(tr)
        # The first four blocks contain formulas only. The fifth has prose tests.
        if len(a) != 5 or len(b) != 5 or a[:4] != b[:4] or (
            hashlib.sha256(a[-1].encode()).hexdigest(),
            hashlib.sha256(b[-1].encode()).hexdigest(),
        ) != (
            "1013d40d4ae62cfc3c8be10788ea41c14015d359bd96a9e1a55b0d3bbcd15ddc",
            "67c8bdc99892378c8dc9ea32faa5dc9de8bc52cb17a55bbb16a713cb7cedd59f",
        ):
            errors.append("interval certificate pseudocode changed")
    if any(tag in src for tag in (
        r"\label{app:scalar}", r"\label{ind:tab:parameters}", r"\label{sec:intermediate}",
        r"\label{sec:central}", r"\label{lb:arithmetic-table}",
    )):
        if numeric_cells(src) != numeric_cells(tr):
            errors.append("table number or sign changed")
    return errors


def numeric_cells(s):
    """Compare numeric literals in each cell, including those outside TeX math."""
    return [
        [re.findall(r"[+\-−]?(?:\d+(?:\.\d*)?|\.\d+)", re.sub(r"\s+", "", c))
         for c in re.split(r"(?<!\\)&", row)]
        for table in re.findall(r"\\begin\{tabular\}.*?\\end\{tabular\}", s, re.S)
        for row in re.split(r"\\\\", table)
    ]


# 0243. The short prose annotations define distinct index sets, cases and
# probability statements. Check their order before ordinary math tokenization.
RECOVERY_ANNOTATIONS = {
    " active": " 为活跃客户",
    " assigned to ": " 分配给 ",
    " bad": " 为坏中心",
    " bad and ": " 为坏中心且 ",
    " blue": " 为蓝色",
    " for all ": " 对所有 ",
    " good": " 为好中心",
    " green": " 为绿色",
    " inactive": " 为非活跃客户",
    " is assigned to ": " 被分配给 ",
    " red": " 为红色",
    "always": "总是成立",
    "and hence": "因而",
    "client class": "客户类别",
    "coefficient": "系数",
    "coefficient calculation": "系数计算",
    "failure parameter ": "失败参数 ",
    "third menu": "第三个候选表",
    "with probability at least ": "成立的概率至少为 ",
}


# In these clauses the second variable comes before the predicate in Chinese.
# Match both indices literally to avoid accepting a change of client or rank.
RECOVERY_CLAUSES = (
    (r"j\text{ is already inactive before the step of }p",
     r"j\text{ 在移除 }p\text{ 的步骤前已不活跃}"),
    (r"j\text{ is removed in the same atomic step as }p",
     r"j\text{ 与 }p\text{ 在同一原子步骤中被移除}"),
    (r"j\in R\text{, rank }q\text{ in }R",
     r"j\in R\text{，在 }R\text{ 中排名为 }q"),
)


# 0244. Preserve the qualification of each sum or case. In the two
# longtables some entries (including s, i and a) occur outside math mode.
THRESHOLD_ANNOTATIONS = {
    " partial": " 的边际概率为正且未饱和", " upper bound": " 的上界",
    "and": "和", "for every client ": "对每个客户 ", "history, graph": "历史、图",
    "if ": "若 ", "mass test succeeds": "质量检验成功", "minimize": "最小化",
    "outer state": "外层状态", "star outcome": "星形舍入结果",
    "subject to": "约束条件", "whenever ": "只要 ",
}


# 0245. Conditions include two inline degrees, the parity cut test
# and the domain of the matching table in the conditional expectation.
MATCHING_ANNOTATIONS = {
    ' and ': ' 且 ',
    ' at ': '，所用划分为 ',
    ' has table ': ' 的计数表为 ',
    ' is a cut': ' 是一个割',
    ' of ': '，其中配对取自 ',
    ' on the fixed vertices': ' 的端点都在固定顶点中',
    'for every internal pair ': '对每个内部配对 ',
    'for every row and column': '对每一行和每一列',
    'otherwise': '其他情形',
    'with ': '其中 ',
    'if \\(g\\) has block degree at most \\(D\\)': '若 \\(g\\) 的块次数至多为 \\(D\\)',
    'for every real function \\(h\\) on \\(Y\\)': '对任意实值函数 \\(h\\)（定义在 \\(Y\\) 上）',
}


def fourier_sectors(diagram):
    """Check the four tensor sectors and the widths of their packed intervals in 0250."""
    labels = re.findall(r"\\node(?:\[[^]]*\])?\s+at\s*\(([\d.]+),([\d.]+)\)\s*\{\$([^$]+)\$\};", diagram)
    wanted = [("1.6", "3.2", r"C\otimes C"), ("4", "3.2", "C"), ("1.6", ".8", "C"),
              ("4", ".8", "1"), ("8.7", "2.4", "4"), ("10.5", "2.4", "2"),
              ("11.7", "2.4", "2"), ("12.6", "2.4", "1")]
    colors = re.findall(r"\\fill\[(sector\w+)\]", diagram)
    if labels != wanted or colors != ["sectorBlue", "sectorGreen", "sectorGold", "sectorPink"] * 2:
        raise ValueError("Fourier sector order, labels or widths changed")
    if (diagram.count("{坐标对}") != 2 or diagram.count("{单点}") != 2
            or "{打包}" not in diagram or r"宽度均形如 $2^k$" not in diagram):
        raise ValueError("Fourier sector legend changed")


def one_tape_schedule(a, b):
    """0263. Check loop nesting, call order and scratch lifetimes in the tabbing program."""
    program = re.compile(r"\\begin\{tabbing\}(.*?)\\end\{tabbing\}", re.S)
    src, dst = program.findall(a), program.findall(b)
    if len(src) != 1 or len(dst) != 1:
        raise ValueError("one-tape schedule missing or duplicated")

    def compact(x):
        return re.sub(r"\s+", "", x)

    wanted = compact(src[0])
    wanted = re.sub(r"\\textbf\{for\}(\$[^$]+\$):", r"\\textbf{依次对}\1\\textbf{执行}", wanted)
    for en, zh in (
        ("(no coordinate or $Y$ loop is active)", "（没有正在执行的坐标循环或 $Y$ 循环）"),
        ("(local lookup)", "（局部查表）"),
        ("release lookup scratch, keeping the scalar $u$", "释放查表临时存储，保留标量 $u$"),
        ("release lookup scratch, keeping scalar $c$ in the frame", "释放查表临时存储，在栈帧中保留标量 $c$"),
        ("(retain $c$ across this call)", "（跨此次调用保留 $c$）"),
        (r";\textit{ discard $b_i$}", r"，\textit{丢弃 $b_i$}"),
        ("discard data from the coordinate, $Y$, and factor loops", "丢弃坐标循环、$Y$ 循环和因子循环的数据"),
    ):
        wanted = wanted.replace(compact(en), compact(zh))
    if wanted != compact(dst[0]):
        raise ValueError("one-tape schedule differs")


def ppad_annotations(source, translated):
    """0262. Preserve gate thresholds, port loads, transcript transitions and locators."""
    glosses = {
        '\\text{or}': '\\text{或}',
        '\\hbox{or}': '\\hbox{或}',
        '\\text{and}': '\\text{且}',
        '\\text{ inputs}': '\\text{ 的输入}',
        '\\text{ gates}': '\\text{ 的门}',
        '\\text{dummies}': '\\text{虚设位置}',
        '\\text{A-parity set}': '\\text{A 校验位集}',
        '\\text{B-parity set}': '\\text{B 校验位集}',
        '\\text{some scratch recurrence or inactive-zero test fails on }W': 'W\\text{ 未通过某项暂存递推测试或非活动时为零的测试}',
        '\\text{raw data, local public constants, and schedule metadata at one\n center}': '\\text{单个中心处的原始数据、局部公开常数及调度元数据}',
        '\\hbox{for some valid }v': '\\hbox{对某个有效的 }v',
        '\\text{raw checker rejects }s^*': '\\text{原始检查器拒绝 }s^*',
        "\\text{number of direct reads at }(b',k',z')": "\\text{在 }(b',k',z')\\text{ 处的直接读取次数}",
        '\\text{uses of any designated wire}': '\\text{任一指定导线的使用次数}',
        '\\text{primary blocks }b': '\\text{主块 }b',
        '\\text{ is independent of }': '\\text{ 不依赖于 }',
        'j_\\alpha<t\\text{ for every }\\alpha\\in S': '\\text{对每个 }\\alpha\\in S\\text{ 都有 }j_\\alpha<t',
        '\\text{otherwise}': '\\text{其他情形}',
        '\\hbox{for all rows, including parity rows.}': '\\hbox{对所有行成立，包括校验行。}',
        'E\\text{ monic of degree }t_{\\rm RS}': 'E\\text{ 首一且次数为 }t_{\\rm RS}',
        '\\text{in }\\F_2': '\\text{在 }\\F_2\\text{ 中}',
        '\\text{then}': '\\text{则}',
        '\\text{ fixed-precision dyadics}': '\\text{ 为固定精度的二进有理数}',
        '\\text{reads of external position }j': '\\text{对外部位置 }j\\text{ 的读取}',
        '\\text{reads of internal base coordinate }j': '\\text{对内部基础坐标 }j\\text{ 的读取}',
        '\\text{if }': '\\text{若 }',
        '\\text{unmatched endpoints of }\\mathcal L': '\\mathcal L\\text{ 的未配对端点}',
        '\\text{radius}': '\\text{半径}',
        '\\text{trial}': '\\text{试验}',
        '\\text{number of potential reads of position }j': '\\text{对位置 }j\\text{ 的潜在读取次数}',
        '\\text{ a forward prefix of length }s': '\\text{ 为长度为 }s\\text{ 的正向前缀}',
        '\\text{ a reconstruction prefix of length }2T-s': '\\text{ 为长度为 }2T-s\\text{ 的重构前缀}',
        '\\text{ from }': '\\text{，起点为 }',
        '\\text{ a valid full transcript}': '\\text{ 为有效的完整计算记录}',
    }
    locators = {
        'Sections~3, 5, and~6': '第~3、5 和~6 节',
        'Theorem~1.2 and Section~1.3': '定理~1.2 和第~1.3 节',
        'Main Theorem': '主定理',
        'p.~626': '第~626 页',
        '\\texttt{mgg\\_graph\\_step}, \\texttt{mgg\\_numerical\\_radius}': '\\texttt{mgg\\_graph\\_step} 和 \\texttt{mgg\\_numerical\\_radius}',
        '\\texttt{mgg\\_numerical\\_radius}': '\\texttt{mgg\\_numerical\\_radius}',
        'Section~4.2, Algorithm~1 and Propositions~4.7--4.8': '第~4.2 节、算法~1 和命题~4.7--4.8',
        'Lemma~3 and Theorems~2--3': '引理~3 和定理~2--3',
        'Theorem~3.4 and Corollary~3.5': '定理~3.4 和推论~3.5',
        'Section~3.1, Definition~3.1 and Claim~3.2': '第~3.1 节、定义~3.1 和断言~3.2',
        'Generic Linear Self-Testing': '一般线性自测试',
        'Section~III-A, Lemma~5 and Theorem~6': '第~III-A 节、引理~5 和定理~6',
        'Proposition~2, Lemma~1, and Section~6': '命题~2、引理~1 和第~6 节',
        'proof of Theorem~2, pp.~4--5': '定理~2 的证明，第~4--5 页',
        'Definition~4 and Theorem~2': '定义~4 和定理~2',
        'Theorem~1.1 and Section~2': '定理~1.1 和第~2 节',
        'Theorem~4 and Appendix~B': '定理~4 和附录~B',
        'Definition~1 and Theorem~1': '定义~1 和定理~1',
        'Appendix~A, Remarks~1--2': '附录~A，注~1--2',
        'Theorem~2.2 and Lemma~A.2': '定理~2.2 和引理~A.2',
        'Appendix~B and Theorem~B.1': '附录~B 和定理~B.1',
        'Definition~8 and Appendix~D': '定义~8 和附录~D',
        'Appendix~C, Case~1': '附录~C，情形~1',
        'Section~4.2': '第~4.2 节',
        'Section~5.1': '第~5.1 节',
        'Theorem~2': '定理~2',
        'Conjecture~2': '猜想~2',
        'Theorem~4.1': '定理~4.1',
        'Section~2.2.2': '第~2.2.2 节',
        'Theorem~1.1': '定理~1.1',
        'Proposition~1': '命题~1',
        'Sections~5--5.1': '第~5--5.1 节',
        'Theorem~1': '定理~1',
        'pp.~299--300': '第~299--300 页',
        'pp.~525--526': '第~525--526 页',
        'Sections~6.2--6.3': '第~6.2--6.3 节',
        'Appendix~A': '附录~A',
        'Sections~3.1--3.2': '第~3.1--3.2 节',
        'Equation~(1)': '式~(1)',
        'Section~7': '第~7 节',
        'Lemma~5': '引理~5',
        'Section~4': '第~4 节',
        'Appendix~B.2--B.3': '附录~B.2--B.3',
        'Section~2.2.1': '第~2.2.1 节',
        'Section~2.1': '第~2.1 节',
        'Proposition~4.4': '命题~4.4',
        'Conjecture~10': '猜想~10',
        'Theorem~4': '定理~4',
        'Section~2.5': '第~2.5 节',
        'Definition~1': '定义~1',
        'Definition~2.6': '定义~2.6',
        'Conjecture~1': '猜想~1',
        'Remark~5.7': '注~5.7',
        'Definition~2.1': '定义~2.1',
        'Table~1': '表~1',
        'Theorem~3.2': '定理~3.2',
        'Lemma~B.2': '引理~B.2',
    }
    cells = {
        'Start frame': '起始帧',
        'Position $j$': '位置 $j$',
        'fill $B_j$ forward': '正向填入 $B_j$',
        'erase $B_j$': '擦除 $B_j$',
        'erase $A_j$': '擦除 $A_j$',
        'fill $A_j$ by reconstruction': '重构并填入 $A_j$',
        'copy $B_j$ to $A_j$': '将 $B_j$ 复制到 $A_j$',
        'copy $A_j$ to $B_j$': '将 $A_j$ 复制到 $B_j$',
        'Reserved roles': '预留的角色',
        'Word roles': '字的角色数',
        'Piece roles': '片段的角色数',
        'Self, predecessor, successor for two seeds': '两个种子各自的本身、前驱和后继',
        'Four incident edges, seven pieces each': '四条关联边，每条七段',
        'Two ordinary junctions': '两个普通接合处',
        'Distinguished source and actual successor': '指定源点及其实际后继',
        'Special vertical and bottom fillet': '特殊竖直段及底部过渡圆弧',
        'Total upper bound': '总数上界',
    }

    def localize(match, pairs):
        tex = match[0]
        for en, zh in pairs.items():
            tex = tex.replace(en, zh)
        return tex

    expected = MATH.sub(lambda m: localize(m, glosses), source)
    annotated = lambda s: [tokens(m[0]) for m in MATH.finditer(s) if NOTE.search(m[0])]
    if annotated(expected) != annotated(translated):
        raise ValueError("PCP-for-PPAD formula changed")
    cites = re.compile(r"\\(cite)\[([^\]]*)\]\{([^{}]+)\}")
    if [(c, locators.get(" ".join(x.split())), k) for c, x, k in cites.findall(source)] != cites.findall(translated):
        raise ValueError("PCP-for-PPAD citation changed")
    table = re.compile(r"\\begin\{tabular\}.*?\\end\{tabular\}", re.S)
    expected = table.sub(lambda m: localize(m, cells), expected)
    if list(map(tokens, table.findall(expected))) != list(map(tokens, table.findall(translated))):
        raise ValueError("PCP-for-PPAD table changed")
    return expected


def depth_five_annotations(source, translated):
    """0261. Check complete annotated formulas, including parity and layer membership."""
    glosses = {
        '\\text{ positive semidefinite}': '\\text{ 为半正定矩阵}',
        '\\text{ even}': '\\text{ 为偶数}',
        '\\text{ odd}': '\\text{ 为奇数}',
        '\\text{ in }V': '\\text{ 属于 }V',
        '\\text{ is in }V': '\\text{ 属于 }V',
        'V\\text{ layers in }I': 'I\\text{ 中的 }V\\text{ 层}',
        'U\\text{ layers in }I': 'I\\text{ 中的 }U\\text{ 层}',
        '\\text{for every interval }I': '\\text{对每个区间 }I',
    }
    locators = {
        'Section~2.2 of the linked author journal manuscript': '链接所指作者期刊稿第~2.2 节',
        'Theorem~1 of the linked preprint': '链接所指预印本定理~1',
        'Theorems~16 and~29 of the cited author version': '所引作者版本定理~16 和~29',
        'Theorem~1.2 and Section~8.2 of the cited preprint': '所引预印本定理~1.2 和第~8.2 节',
        'Theorem~1.4 and the following comparison': '定理~1.4 及其后的比较',
        'Theorem~1': '定理~1',
        'Theorem~1.1': '定理~1.1',
        'Theorem~4.2': '定理~4.2',
        'Theorem~10': '定理~10',
        'Theorem~24': '定理~24',
        'Corollary~1.3': '推论~1.3',
        'Corollary~3': '推论~3',
        'Corollary~4 and the following discussion': '推论~4 及其后的讨论',
        'Definition~2.1 and Lemma~3.1': '定义~2.1 和引理~3.1',
    }
    diagrams = {
        'Same neighboring types': '相邻类型相同',
        'Different neighboring types': '相邻类型不同',
        'Two independent labels\\\\$n^2$ choices': '两个独立的标号\\\\有 $n^2$ 种选择',
        'All four labels equal\\\\$n$ choices': '四个标号全部相等\\\\有 $n$ 种选择',
    }

    def localize(math):
        if not NOTE.search(math):
            return math
        normalized = math
        for en, zh in glosses.items():
            normalized = normalized.replace(en, zh)
        return normalized

    expected = MATH.sub(lambda m: localize(m[0]), source)
    annotated = lambda s: [tokens(m[0]) for m in MATH.finditer(s) if NOTE.search(m[0])]
    if annotated(expected) != annotated(translated):
        raise ValueError("Depth five formula changed")
    cites = re.compile(r"\\(citep?)\[([^\]]*)\]\{([^{}]+)\}")
    if [(c, locators.get(" ".join(x.split())), k) for c, x, k in cites.findall(source)] != cites.findall(translated):
        raise ValueError("Depth five citation changed")

    def redraw(match):
        tex = match[0]
        for en, zh in diagrams.items():
            tex = tex.replace(en, zh)
        return tex

    expected = TIKZ.sub(redraw, expected)
    if TIKZ.findall(expected) != TIKZ.findall(translated):
        raise ValueError("Depth five path pairing diagram changed")
    return expected


def height_three_annotations(source, translated):
    """0260. Check complete annotated formulas, including bounds and logical connectives."""
    glosses = {
        '\\text{side of }\\alpha': '\\alpha\\text{ 所在侧}',
        '\\text{in }\\mathbb T': '\\text{在 }\\mathbb T\\text{ 中}',
        '\\text{in every batch coordinate }c': '\\text{对该批中的每个坐标 }c',
        '\\text{ is within the chosen tolerance of }v_{p_i}': '\\text{ 与 }v_{p_i}\\text{ 的距离在选定的容差内}',
        '\\text{ has covering radius less than }\\rho': '\\text{ 的覆盖半径小于 }\\rho',
        '\\text{the first inner marker in }[z_j(t),z_j(t)+H_u]': '[z_j(t),z_j(t)+H_u]\\text{ 中的首个内部标记}',
        '\\text{left}': '\\text{左侧}',
        '\\text{right}': '\\text{右侧}',
        '\\text{or}': '\\text{或}',
        '\\text{ and }': '\\text{ 且 }',
    }
    locators = {
        'Section~2': '第~2 节',
        'Section~4': '第~4 节',
        'Section~3.1': '第~3.1 节',
        'Section~4.1': '第~4.1 节',
        'p.~537': '第~537 页',
        'Proposition~2.5': '命题~2.5',
        'Theorem~2.25': '定理~2.25',
        'Theorems~7.3 and~7.8': '定理~7.3 和~7.8',
        'Theorem~1.1 and Sections~2--7': '定理~1.1 和第~2--7 节',
        'Theorem~1.1 and Sections~2--6': '定理~1.1 和第~2--6 节',
        'Lemmas~2.2--2.3': '引理~2.2--2.3',
        'Lemmas~2.1--2.2': '引理~2.1--2.2',
        'Lemmas~3.2--3.4': '引理~3.2--3.4',
        'Lemma~2.3': '引理~2.3',
        'Lemma~3.1': '引理~3.1',
        'Lemma~2': '引理~2',
        'Lemma~7.1 and Proposition~7.2': '引理~7.1 和命题~7.2',
        'Lemma~8.1 and Proposition~8.2': '引理~8.1 和命题~8.2',
    }
    diagrams = {
        'early slots\\\\$s+p$, $p\\in\\mathcal P$': '前段槽位\\\\$s+p$, $p\\in\\mathcal P$',
        'inner windows\\\\and outer cuts': '内部窗口\\\\与外层切分点',
        'end searches\\\\and seed windows': '终点搜索\\\\与种子窗口',
        'When the end rule succeeds at one origin': '终点规则在一个原点处成功时',
        'Smaller search $\\eta$: episode end}\\\\[2pt]\n   $q_0=\\eta$ if present; otherwise $q_0$ is\\\\\n   the first mismatch after the seed.\\\\[2pt]\n   The exact endpoint is $b=q_0+L_{\\rm tail}$.': '小范围搜索 $\\eta$ 确定片段终点}\\\\[2pt]\n   有标记时 $q_0=\\eta$，否则 $q_0$ 为\\\\\n   种子之后的首次失配位置。\\\\[2pt]\n   精确终点为 $b=q_0+L_{\\rm tail}$。',
        'Larger search $\\zeta$: clock anchor}\\\\[2pt]\n   $q=\\zeta$ if present; otherwise $q=q_0$.\\\\[2pt]\n   A present $\\zeta$ need not equal $\\eta$.': '大范围搜索 $\\zeta$ 确定时钟锚点}\\\\[2pt]\n   有标记时 $q=\\zeta$，否则 $q=q_0$。\\\\[2pt]\n   即使 $\\zeta$ 存在也未必等于 $\\eta$。',
        "Suffix decoder: candidates $\\tau_{p'}=k+L-p'$, for every $p'\\in\\mathcal P$": "后缀解码器的候选原点为 $\\tau_{p'}=k+L-p'$，其中 $p'\\in\\mathcal P$ 取遍全部槽位",
        "Read every bounded search and inspection required by the decoder.\\\\\n   Missing required data cause rejection. Compute all $\\zeta(\\tau_{p'})$.": "读取解码器要求的每项有界搜索和查看的数据。\\\\\n   若缺少所需数据就拒绝。计算所有的 $\\zeta(\\tau_{p'})$。",
        'Every larger search is present}\\\\[4pt]\n   Use $Q_\\tau=\\zeta(\\tau)$ for every candidate.\\\\[4pt]\n   These clock anchors are bounded.\\\\\n   No reference mismatch test is needed.': '每次大范围搜索都找到标记}\\\\[4pt]\n   对每个候选取 $Q_\\tau=\\zeta(\\tau)$。\\\\[4pt]\n   这些时钟锚点都是有界的。\\\\\n   无须检验参考原点处的失配。',
        "Some larger search is absent}\\\\[4pt]\n   Require every $\\eta(\\tau)=\\bot$ and all seeds.\\\\\n   Check one fixed reference origin's exact end\\\\\n   and its first mismatch $q_{\\rm ref}$.\\\\[2pt]\n   Use $Q_\\tau=\\zeta(\\tau)$ if present;\\\\\n   otherwise use $Q_\\tau=q_{\\rm ref}$.": '有大范围搜索未找到标记}\\\\[4pt]\n   要求各 $\\eta(\\tau)=\\bot$ 且所有种子可用。\\\\\n   检验固定参考原点处的精确终点\\\\\n   及首次失配位置 $q_{\\rm ref}$。\\\\[2pt]\n   有标记时取 $Q_\\tau=\\zeta(\\tau)$，\\\\\n   否则取 $Q_\\tau=q_{\\rm ref}$。',
        "Require exactly one slot $p'$ with\n   $Z(\\tau_{p'})\\ \\lor\\ A_*(\\tau_{p'},Q_{\\tau_{p'}})$.\\\\\n   Test every slot, including every metadata kind.": "要求恰有一个槽位 $p'$ 满足\n   $Z(\\tau_{p'})\\ \\lor\\ A_*(\\tau_{p'},Q_{\\tau_{p'}})$。\\\\\n   检验所有槽位，涵盖每种辅助数据。",
        'In both branches:} check the exact end at the decoded origin.': '两个分支均须}在解码得到的原点处检验精确终点。',
    }

    def localize(math):
        if not NOTE.search(math):
            return math
        normalized = math
        for en, zh in glosses.items():
            normalized = normalized.replace(en, zh)
        return normalized

    expected = MATH.sub(lambda m: localize(m[0]), source)
    annotated = lambda s: [tokens(m[0]) for m in MATH.finditer(s) if NOTE.search(m[0])]
    if annotated(expected) != annotated(translated):
        raise ValueError("Height three formula changed")
    cites = re.compile(r"\\(citep?)\[([^\]]*)\]\{([^{}]+)\}")
    if [(c, locators.get(" ".join(x.split())), k) for c, x, k in cites.findall(source)] != cites.findall(translated):
        raise ValueError("Height three citation changed")

    def redraw(match):
        tex = match[0]
        for en, zh in diagrams.items():
            tex = tex.replace(en, zh)
        return tex

    expected = TIKZ.sub(redraw, expected)
    if TIKZ.findall(expected) != TIKZ.findall(translated):
        raise ValueError("Height three episode or decoder diagram changed")
    return expected


def height_four_annotations(source, translated):
    """0259. Check complete annotated formulas, including stages and quantifiers."""
    glosses = {
        '\\text{in }\\mathbb T': '\\text{在 }\\mathbb T\\text{ 中}',
        '\\text{or no scale is usable at }t': '\\text{或在 }t\\text{ 处没有可用尺度}',
        '\\text{hence}': '\\text{从而}',
        '\\text{coordinate}': '\\text{该坐标}',
        '\\text{ for some integer }': '\\text{ 对某个整数 }',
        '\\text{ is contained in the diagonal}': '\\text{ 包含于对角线中}',
        '\\text{ or }': '\\text{ 或 }',
        '\\text{there exists }': '\\text{存在 }',
        '\\text{ with }': '\\text{ 使得 }',
        '\\text{stage 1}': '\\text{第 1 阶段}',
        '\\text{stage 0}': '\\text{第 0 阶段}',
        '\\text{main split}': '\\text{主切分}',
    }
    locators = {
        'Theorem~3.4': '定理~3.4',
        'Theorem~7.3': '定理~7.3',
        'Theorem~8.1': '定理~8.1',
        'Theorem~1.1': '定理~1.1',
        'p.~537': '第~537 页',
        'Corollary~4.7': '推论~4.7',
        'Sections~2--4': '第~2--4 节',
        'Section~2': '第~2 节',
        'Lemma~2': '引理~2',
        'Section~2, pp.~616--617': '第~2 节，第~616--617 页',
        'Section~3, Lemmas~3.2--3.4': '第~3 节，引理~3.2--3.4',
    }
    diagrams = {
        'buffer $1$\\\\stage $1$\\\\cuts': '缓冲区 $1$\\\\第 $1$ 阶段\\\\切分点',
        'buffer $0$\\\\stage $0$\\\\cuts': '缓冲区 $0$\\\\第 $0$ 阶段\\\\切分点',
        'inner controls\\\\$B_0,\\ldots,B_l$\\\\main cuts': '内部控制数据\\\\$B_0,\\ldots,B_l$\\\\主切分点',
        'end controls\\\\and seed': '终点控制数据\\\\与种子',
        'arbitrarily long\\\\periodic continuation': '任意长的\\\\周期延续',
        'fixed tail': '定长尾部',
        'Long-continuation case shown; all solid control regions have fixed finite span.': '图示为延续很长的情形。所有用实线画出的控制区域的跨度均固定且有限。',
        'stage 1\\\\split': '第 1 阶段\\\\切分',
        'stage 0\\\\split': '第 0 阶段\\\\切分',
        'main\\\\split': '主切分',
        'recover $g_1$': '恢复 $g_1$',
        'recover $g_0$': '恢复 $g_0$',
        '$g_2$ on $D_2^*$\\\\height $0$': '$g_2$ 在 $D_2^*$ 上\\\\高度 $0$',
        '$g_2$ on $D_1^*$\\\\height $2$': '$g_2$ 在 $D_1^*$ 上\\\\高度 $2$',
        '$g_1$ on $D_1^*$\\\\height $2$': '$g_1$ 在 $D_1^*$ 上\\\\高度 $2$',
        '$g_1$ on $D_0^*$\\\\height $3$': '$g_1$ 在 $D_0^*$ 上\\\\高度 $3$',
        '$g_0$ on $D_0^*$\\\\height $3$': '$g_0$ 在 $D_0^*$ 上\\\\高度 $3$',
        '$g_0$ on $E^*$\\\\height $4$': '$g_0$ 在 $E^*$ 上\\\\高度 $4$',
    }

    def localize(math):
        if not NOTE.search(math):
            return math
        normalized = " ".join(math.split())
        for en, zh in glosses.items():
            normalized = normalized.replace(en, zh)
        return normalized

    expected = MATH.sub(lambda m: localize(m[0]), source)
    annotated = lambda s: [tokens(m[0]) for m in MATH.finditer(s) if NOTE.search(m[0])]
    if annotated(expected) != annotated(translated):
        raise ValueError("Height four formula changed")
    cites = re.compile(r"\\(citep?)\[([^\]]*)\]\{([^{}]+)\}")
    if [(c, locators.get(" ".join(x.split())), k) for c, x, k in cites.findall(source)] != cites.findall(translated):
        raise ValueError("Height four citation changed")

    def redraw(match):
        tex = match[0]
        for en, zh in diagrams.items():
            tex = tex.replace(en, zh)
        return tex

    expected = TIKZ.sub(redraw, expected)
    if TIKZ.findall(expected) != TIKZ.findall(translated):
        raise ValueError("Height four timeline or stages diagram changed")
    return expected


def monoid_height_annotations(source, translated):
    """0258. Check complete annotated formulas, including stages and quantifiers."""
    glosses = {
        '\\text{side of }\\alpha': '\\alpha\\text{ 所在侧}',
        '\\text{every prime factor of }n_2\\text{ exceeds }': 'n_2\\text{ 的每个素因子都大于 }',
        '\\text{first inner marker in } [z_\\lambda(t)-H,z_\\lambda(t)+H]': '[z_\\lambda(t)-H,z_\\lambda(t)+H]\\text{ 内的首个内部标记}',
        '\\text{first end marker in } [z_\\bullet(t)-d_\\bullet,z_\\bullet(t)+d_\\bullet]': '[z_\\bullet(t)-d_\\bullet,z_\\bullet(t)+d_\\bullet]\\text{ 内的首个终点标记}',
        '\\text{ is stable within }w_E': '\\text{ 在 }w_E\\text{ 范围内稳定}',
        '\\text{ stable within }w_E': '\\text{ 在 }w_E\\text{ 范围内稳定}',
        '\\text{ is stable within }R_1\\text{ for every }\\lambda': '\\text{ 在 }R_1\\text{ 范围内稳定，对每个 }\\lambda',
        '\\text{ coordinate}': '\\text{ 坐标}',
        '\\text{left}': '\\text{左侧}',
        '\\text{right}': '\\text{右侧}',
        '\\text{for }': '\\text{对 }',
        '\\text{for at least one coordinate in its batch}': '\\text{对该批中至少一个坐标}',
        '\\text{in every coordinate of its batch}': '\\text{在该批的每个坐标上}',
        '\\text{ with }': '\\text{ 使得 }',
        '\\text{the true history has a perfect aligned trial}': '\\text{实际历史有一个完美的对齐试验}',
        '\\text{there is }': '\\text{存在 }',
        '\\text{empty residual graph tests}': '\\text{空剩余类的图像检验}',
        '\\text{height bound}': '\\text{高度上界}',
        '\\text{main split}': '\\text{主切分}',
        '\\text{periodic-window split}': '\\text{周期窗口切分}',
        '\\text{stage 0: secondary, primary}': '\\text{第 0 阶段，先次级切分、后初级切分}',
        '\\text{stage 1: secondary, primary}': '\\text{第 1 阶段，先次级切分、后初级切分}',
        '\\text{stage 2: secondary, primary}': '\\text{第 2 阶段，先次级切分、后初级切分}',
        '\\text{stage 3: secondary, primary}': '\\text{第 3 阶段，先次级切分、后初级切分}',
        '\\text{stage 4: secondary, primary}': '\\text{第 4 阶段，先次级切分、后初级切分}',
        '\\text{successive computation}': '\\text{依次进行的计算}',
        '\\text{for some integer }': '\\text{对某个整数 }',
        '\\text{ has no inner marker}': '\\text{ 中没有内部标记}',
        '\\text{for some }': '\\text{存在 }',
        '\\text{some main trial is perfectly predicted}': '\\text{有一个主试验的预测完全正确}',
        '\\hbox{measurement nodes}': '\\hbox{个测量节点}',
        '\\hbox{leaves}': '\\hbox{个叶节点}',
    }
    locators = {
        '\\S1': '第~1 节',
        'p.~537': '第~537 页',
        'p.~46': '第~46 页',
        'Lemma~2': '引理~2',
        'Lemmas~3.2--3.4': '引理~3.2--3.4',
        '\\S3, Lemmas~3.2--3.4': '第~3 节，引理~3.2--3.4',
        'Theorem~4.6 and Corollary~4.7': '定理~4.6 和推论~4.7',
        'Theorem~1.1': '定理~1.1',
        'Theorem~3.4': '定理~3.4',
        'Theorem~3.6': '定理~3.6',
    }
    diagrams = {
        '{seed 1}': '{种子 1}',
        '{seed 2}': '{种子 2}',
        '{seed 3}': '{种子 3}',
        '{seed union agrees with $\\pi$}': '{种子的并与 $\\pi$ 一致}',
        '{continuation}': '{延续}',
        '{first mismatch}': '{首次失配}',
        '{outer trials\\\\and windows}': '{外层试验\\\\及窗口}',
        '{end rule\\\\and padding}': '{终点规则\\\\及填充}',
    }

    witness_rows = {
        ' 0 & \\(q-t\\in W_1\\), or \\(\\mathcal A(t)\\) and no main trial is perfectly\n predicted at these boundaries;': ' 0 & \\(q-t\\in W_1\\)，或者 \\(\\mathcal A(t)\\) 成立且在这些边界上没有任何主试验得到完美预测。',
        ' 1 & some \\(u_\\lambda(t)\\) changes under a shift of magnitude at most \\(R_1\\);': ' 1 & 某个 \\(u_\\lambda(t)\\) 在大小至多为 \\(R_1\\) 的某次平移下发生变化。',
        ' 2 & \\(q-t\\in W_2\\);': ' 2 & \\(q-t\\in W_2\\)。',
        ' 3 & some \\([z_\\lambda(t)-H,z_\\lambda(t)+H]\\) is markerless, but an inner\n marker lies among the next \\(2R_2\\) positions to its right;': ' 3 & 某个 \\([z_\\lambda(t)-H,z_\\lambda(t)+H]\\) 中无标记，但紧接其右的 \\(2R_2\\) 个位置中有内部标记。',
        ' 4 & \\(\\eta(t)\\) changes under a shift of magnitude at most \\(w_E\\).\n': ' 4 & \\(\\eta(t)\\) 在大小至多为 \\(w_E\\) 的某次平移下发生变化。\n',
    }
    for en, zh in witness_rows.items():
        source = source.replace(en, zh)
        if source.count(zh) != translated.count(zh):
            raise ValueError("Monoid obstruction predicate changed")

    def localize(math):
        if not NOTE.search(math):
            return math
        normalized = " ".join(math.split())
        for en, zh in glosses.items():
            normalized = normalized.replace(en, zh)
        return normalized

    expected = MATH.sub(lambda m: localize(m[0]), source)
    annotated = lambda s: [tokens(m[0]) for m in MATH.finditer(s) if NOTE.search(m[0])]
    if annotated(expected) != annotated(translated):
        raise ValueError("Monoid split formula changed")
    cites = re.compile(r"\\cite\[([^\]]*)\]\{([^{}]+)\}")
    if [(locators.get(" ".join(x.split())), k) for x, k in cites.findall(source)] != cites.findall(translated):
        raise ValueError("Monoid height citation changed")

    def redraw(match):
        tex = match[0]
        for en, zh in diagrams.items():
            tex = tex.replace(en, zh)
        return tex

    expected = TIKZ.sub(redraw, expected)
    if TIKZ.findall(expected) != TIKZ.findall(translated):
        raise ValueError("Monoid seed or buffer diagram changed")
    return expected


def variable_wl_annotations(source, translated):
    """0257. Match all port glosses, consistency polarity and complete diagrams."""
    labels = {
        ', port ': '，端口 ',
        'for every ': '对每个 ',
        'the instance is consistent': '实例一致',
        'source type': '源类型',
        'destination type': '目标类型',
        ' for each true input port ': ' 对每个取值为真的输入端口 ',
        'each coordinate image': '每个坐标的像',
        ' is real': ' 是实际类型',
        ' is internal to the wire of ': ' 是下列模式的导线的内部类型：',
        'whenever ': '只要 ',
        'for a horizontal in row \\(i\\) at type \\(t\\)': '对第 \\(i\\) 行类型 \\(t\\) 处的水平边',
        'for a vertical on \\(\\ell=tu\\)': '对 \\(\\ell=tu\\) 上的竖直边',
        'or': '或',
        'on every support link ': '对支集中的每个连接段 ',
        ' is a vector space': ' 是向量空间',
        'to': '与',
        'Duplicator wins on \\(W^0,W^1\\) with \\(K\\) slots': '复制者在 \\(W^0,W^1\\) 上用 \\(K\\) 个槽获胜',
        ' does not accept ': ' 不接受 ',
        'the circuit has no true terminal test': '电路没有取值为真的末端检验门',
        'the scalar-image instance is consistent': '标量像实例一致',
    }
    locators = {
        'Section~2.2 and Theorem~1': '第~2.2 节和定理~1',
        'Sections~3--4': '第~3--4 节',
        'Theorem~1.1': '定理~1.1',
        'Theorem~5.2 and Corollary~6.5': '定理~5.2 和推论~6.5',
        'Theorem~5 and the preceding question, p.~82:3': '定理~5 及其前的问题，第~82:3 页',
        'Theorem~19': '定理~19',
        'Sections~4 and~6': '第~4 节和第~6 节',
        'Definition~4': '定义~4',
        'author manuscript, Lemma~14 and Section~5.4': '作者手稿，引理~14 和第~5.4 节',
        'Section~5': '第~5 节',
        'Section~3': '第~3 节',
    }
    diagram = {
        'one square in row \\(i\\)\\\\[3pt]on the link \\(\\ell=tu\\)': '第 \\(i\\) 行的一个方块\\\\[3pt]所在连接段为 \\(\\ell=tu\\)',
        'deleted': '已删',
        'block \\(B\\)': '块 \\(B\\)',
        'block \\(C\\)': '块 \\(C\\)',
        'proper\\\\spine': '非零通道的\\\\脊路径顶点',
        'leaf \\(z\\)': '叶 \\(z\\)',
        'leaf \\(w\\)': '叶 \\(w\\)',
        'prefix\\\\path': '前缀\\\\路径',
        'equality\\\\matching': '等值\\\\匹配',
        'Starting ring': '起始环',
        'All squares marked': '所有方块均已标记',
        'Ending ring': '终止环',
        'replace\\\\row by row': '逐行\\\\替换',
        'First phase: keep \\(\\alpha_i\\) on the \\(t\\)-horizontal': '第一阶段，保持 \\(\\alpha_i\\)（\\(t\\) 侧水平读数）',
        'Second phase: keep \\(\\beta_i\\) on the \\(u\\)-horizontal': '第二阶段，保持 \\(\\beta_i\\)（\\(u\\) 侧水平读数）',
        'place \\(B_i\\)': '放置 \\(B_i\\)',
        'place \\(U_i\\)': '放置 \\(U_i\\)',
        'discard \\(T_i\\)': '撤去 \\(T_i\\)',
        'discard \\(B_i\\)': '撤去 \\(B_i\\)',
        '\\(\\count\\) occupied': '\\(\\count\\) 槽已占用',
        '$c=\\operatorname{col}(v)$ edges': '$c=\\operatorname{col}(v)$ 条边',
        'private color path': '专属颜色路径',
        'edge for \\(vw\\)': '对应于 \\(vw\\) 的边',
        'neighbor gadget\\\\cropped': '相邻构件\\\\仅示局部',
    }
    text = re.compile(r"\\text\{([^{}]*)\}")
    try:
        expected = text.sub(lambda m: r"\text{" + labels[m[1]] + "}", source)
    except KeyError as exc:
        raise ValueError("Unknown WL equation annotation") from exc
    old = r"\text{ 是下列模式的导线的内部类型：}e"
    new = r"\text{ 是模式 }e\text{ 的导线的内部类型}"
    expected = expected.replace(old, new)
    if expected.count(new) != translated.count(new) or text.findall(expected) != text.findall(translated):
        raise ValueError("Variable-dimension WL equation text changed")
    cites = re.compile(r"\\citep\[([^\]]*)\]\{([^{}]+)\}")
    if [(locators.get(" ".join(x.split())), k) for x, k in cites.findall(source)] != cites.findall(translated):
        raise ValueError("Variable-dimension WL citation changed")

    def localize(match):
        tex = match[0]
        for en, zh in diagram.items():
            tex = tex.replace(en, zh)
        return tex

    localized = TIKZ.sub(localize, source)
    if TIKZ.findall(localized) != TIKZ.findall(translated):
        raise ValueError("Variable-dimension WL diagram changed")
    # The hyphen in scalar-image belongs to the validated English gloss.
    return localized.replace(r"\text{the scalar-image instance is consistent}",
                             r"\text{标量像实例一致}")


def wl_time_annotations(source, translated):
    """0256. Bound quantifiers, diagonal cutoff, ports, references and seam."""
    labels = {
        'for every integer ': '对每个整数 ',
        'for every ': '对每个 ',
        ' and every ': ' 和每个 ',
        'or': '或',
        'on a horizontal edge in row $i$ at type $t$': '对第 $i$ 行类型 $t$ 处的水平边',
        'on a vertical edge of link $\\ell=tu$': '对连接段 $\\ell=tu$ 上的竖直边',
        ' for each true input port ': ' 对每个取值为真的输入端口 ',
        'port 1 of ': '端口 1，所属的门为 ',
        'port 2 of ': '端口 2，所属的门为 ',
        ' does not accept the full word ': ' 对完整输入字 ',
        ' within ': ' 未能在 ',
        ' steps': ' 步内接受',
        '-': '-',
    }
    locators = {
        'Theorem~33 and Corollary~34': '定理~33 和推论~34',
        'Main Theorem~1': '主定理~1',
        'Theorem~1.2 and Sections~2--4': '定理~1.2 及第~2--4 节',
        'Theorem~5': '定理~5',
        'arXiv v2, Theorem~34': 'arXiv 第 2 版，定理~34',
        'Theorem~1.1': '定理~1.1',
        'Theorem~1': '定理~1',
        'Section~6, Theorem~7': '第~6 节，定理~7',
        'Section~2.2 and Theorem~1': '第~2.2 节和定理~1',
        'Lemma~2': '引理~2',
        'arXiv v2, Lemma~7': 'arXiv 第 2 版，引理~7',
        'Section~5, Lemmas~19, 29, and~30': '第~5 节，引理~19、29 和~30',
        'Section~4': '第~4 节',
        'proof of Theorem~1': '定理~1 的证明',
    }
    diagram = {
        'One square block': '一个方块',
        'Site blocks for one address, $r=4$': '一个地址的位点块，$r=4$',
        'row $4$ (seam)': '第 $4$ 行（接缝）',
    }
    text = re.compile(r"\\text\{([^{}]*)\}")
    if [labels.get(x) for x in text.findall(source)] != text.findall(translated):
        raise ValueError("WL time bound equation text changed")
    cites = re.compile(r"\\cite\[([^\]]*)\]\{([^{}]+)\}")
    if [(locators.get(" ".join(x.split())), k) for x, k in cites.findall(source)] != cites.findall(translated):
        raise ValueError("WL time bound citation changed")
    def localize(tex):
        for en, zh in diagram.items():
            tex = tex.replace(en, zh)
        return tex
    if [localize(x) for x in TIKZ.findall(source)] != TIKZ.findall(translated):
        raise ValueError("Corner diagram or labels changed")


def identification_annotations(source, translated):
    """0255. Compare all formula glosses and keep both square and ring drawings intact."""
    labels = {
        ' is real': ' 是实际类型',
        ' is internal to wire ': ' 是导线上的内部类型，导线为 ',
        ' is not the last link of ': ' 不是末段，所属导线为 ',
        ' is the last link of ': ' 是末段，所属导线为 ',
        ' on ': ' 位于 ',
        'for all ': '对所有 ',
        ' from ': ' 从 ',
        ' through ': ' 到 ',
        'when $B$ is a square in row $i$ on link $\\ell$.': '当 $B$ 是第 $i$ 行连接段 $\\ell$ 上的方块时。',
        ' in the support': ' 在支撑中',
        'for a horizontal edge in row $i$ at type $t$': '对第 $i$ 行类型 $t$ 处的水平边',
        'for a vertical edge on $\\ell=tu$': '对 $\\ell=tu$ 上的竖直边',
        ' in the support of ': ' 属于以下分支的支撑：',
        'schema': '模式',
        'source form': '源形式',
        'destination form': '目标形式',
        'address map on ': '地址映射的定义域为 ',
        ' primary': ' 是主要类型',
    }
    locators = {
        'Theorems~3--4': '定理~3--4',
        'Theorem~5': '定理~5',
        'Theorem~19': '定理~19',
        'Lemma~8 and Claim~9': '引理~8 及断言~9',
        'Section~4': '第~4 节',
        'Figure~2': '图~2',
        'Proposition~3.2': '命题~3.2',
        'Section~5': '第~5 节',
    }
    # Some Chinese descriptions surround the variable rather than precede it.
    # Compare the expected TeX of each complete gloss and its interior variable.
    split = (
        ('\\text{ 是导线上的内部类型，导线为 }e', '\\text{ 是导线 }e\\text{ 的内部类型}'),
        ('\\text{ 不是末段，所属导线为 }e', '\\text{ 不是导线 }e\\text{ 的末段}'),
        ('\\text{ 是末段，所属导线为 }e', '\\text{ 是导线 }e\\text{ 的末段}'),
        ('\\text{ 属于以下分支的支撑：}D', '\\text{ 在 }D\\text{ 的支撑中}'),
        ('\\text{ 位于 }e', '\\text{ 在 }e\\text{ 上}'),
        ('\\text{地址映射的定义域为 }D_l', '\\text{地址映射（定义域为 }D_l\\text{）}'),
        ('\\text{ 位于 }B_l', '\\text{（类型 }B_l\\text{）}'),
        ('\\text{ 位于 }P', '\\text{（类型 }P\\text{）}'),
        ('\\text{ 位于 }R', '\\text{（类型 }R\\text{）}'),
    )
    text = re.compile(r"\\text\{([^{}]*)\}")
    try:
        expected = text.sub(lambda m: r"\text{" + labels[m[1]] + "}", source)
    except KeyError as exc:
        raise ValueError("Unexpected graph identification equation gloss") from exc
    for old, new in split:
        expected = expected.replace(old, new)
        if expected.count(new) != translated.count(new):
            raise ValueError("Graph identification annotated variable changed")
    if text.findall(expected) != text.findall(translated):
        raise ValueError("Graph identification equation gloss changed")
    cites = re.compile(r"\\cite\[([^\]]*)\]\{([^{}]+)\}")
    if [(locators.get(" ".join(x.split())), k) for x, k in cites.findall(source)] != cites.findall(translated):
        raise ValueError("Graph identification citation location changed")
    en = "node[right,text=black]{deleted}"
    zh = "node[right,text=black]{已删}"
    if [x.replace(en, zh) for x in TIKZ.findall(source)] != TIKZ.findall(translated):
        raise ValueError("Site ring or square diagram changed")
    return TIKZ.sub(lambda m: m[0].replace(zh, en), translated)


def parity_helper(source, translated):
    """0254. The edge to the third main type has no label constraint."""
    en = r"\draw (helper) -- node[test,sloped,above] {unrestricted} (right);"
    zh = en.replace("unrestricted", "无限制")
    if source.count(en) != 1 or source.replace(en, zh) != translated:
        raise ValueError("Helper incidence, label or edge changed")
    return source


def parity_annotations(source, translated):
    """0254. Preserve the two dimensions, negation, missing types and citation locations."""
    labels = {
        'joint refinement': '联合细化',
        'separate refinement': '分别细化',
        'the choice system has no successful choice': '该选择系统没有成功选择',
        'for every main type \\(\\ell\\) absent from \\(S\\).': '对每个主类型 \\(\\ell\\)，只要它未在 \\(S\\) 中出现。',
        'outer sides ': '外侧 ',
    }
    text = re.compile(r"\\text\{([^{}]*)\}")
    if [labels.get(x) for x in text.findall(source)] != text.findall(translated):
        raise ValueError("Parity-lift condition changed")
    locators = {
        'Corollary~1, p.~523': '推论~1，第~523 页',
        'Lemma~4.4 and proof of Theorem~4.1': '引理~4.4 及定理~4.1 的证明',
        'Section~6': '第~6 节',
        'Theorem~1.1': '定理~1.1',
        'author version, Section~6.2': '作者版第~6.2 节',
        'pp.~520--523': '第~520--523 页',
        'preprint version, Definition~3.1': '预印本定义~3.1',
        'preprint version, Definition~3.1, Theorem~3.6 and Lemma~3.8': '预印本定义~3.1、定理~3.6 及引理~3.8',
        'preprint version, Theorem~1 and Corollary~34': '预印本定理~1 及推论~34',
        'preprint version, Theorem~3.6 and Lemma~3.8': '预印本定理~3.6 及引理~3.8',
    }
    cites = re.compile(r"\\citep\[([^\]]*)\]\{([^{}]+)\}")
    if [(locators.get(" ".join(x.split())), k) for x, k in cites.findall(source)] != cites.findall(translated):
        raise ValueError("Parity-lift citation location changed")


def sensitivity_annotations(source, translated):
    """0253. Preserve gate direction, predicate indices and the attribution."""
    labels = {
        'for every edge ': '对每条边 ',
        ' within ': '，其中两端点均在 ',
        'for every ': '对每个 ',
        'for all ': '对所有 ',
        'and hence': '从而',
    }
    text = re.compile(r"\\text\{([^{}]*)\}")
    if [labels.get(x) for x in text.findall(source)] != text.findall(translated):
        raise ValueError("Sensitivity quantifier or inference changed")
    locators = {
        'Section~2': '第~2 节',
        'Section~4': '第~4 节',
        'Theorem~1': '定理~1',
        'Theorem~1.5': '定理~1.5',
        'Corollary~4.2': '推论~4.2',
        'Sections~3.1 and~5.2--5.5': '第~3.1 节及第~5.2--5.5 节',
        'Section~4, Lemma~1': '第~4 节，引理~1',
        'Section~1': '第~1 节',
    }
    cites = re.compile(r"\\cite\[([^\]]*)\]\{([^{}]+)\}")
    if [(locators.get(" ".join(x.split())), k) for x, k in cites.findall(source)] != cites.findall(translated):
        raise ValueError("Sensitivity citation locator changed")
    terms = {
        r'Row \(i\): all \(r\) children': r'第 \(i\) 行的全部 \(r\) 个子输入',
        r'Row \(j\): child \(a(i,j)\)': r'第 \(j\) 行的第 \(a(i,j)\) 个子输入',
        r'One target condition\\per child in row \(i\)': r'第 \(i\) 行的每个子输入\\对应一个目标条件',
        r'One gate condition\\per outgoing neighbour \(j\)': r'每个出邻点 \(j\)\\对应一个门控条件',
    }
    images = TIKZ.findall(source)
    for before, after in terms.items():
        images = [x.replace(before, after) for x in images]
    if images != TIKZ.findall(translated):
        raise ValueError("Target or gate condition changed")
    foot = re.compile(r"\\footnote\{([^{}]*)\}")
    for a, b in zip(foot.findall(source), foot.findall(translated), strict=True):
        if not all(name in a and name in b for name in ("Meiburg", "GPT-5.6-Sol", "Lean")):
            raise ValueError("Sensitivity footnote attribution changed")


def switch_annotations(source, translated):
    """0252. Match the six math glosses, citation locators and the four encodings."""
    labels = {
        ' is a switch neighbor of ': ' 交换相邻于 ',
        ' a switch neighbor of ': ' 交换相邻于 ',
        ' is constant': ' 为常数',
        ' for every ': ' 对每个 ',
        'intersection of size one': '交集大小为一',
        'disjoint': '互不相交',
    }
    text = re.compile(r"\\text\{([^{}]*)\}")
    if [labels.get(x) for x in text.findall(source)] != text.findall(translated):
        raise ValueError("Switch condition or slice label changed")
    locators = {
        'Corollary~10.1': '推论~10.1',
        'Equation~(1.11)': '式~(1.11)',
        'Conjecture~1.1': '猜想~1.1',
        'Theorem~3': '定理~3',
        'Equation~(3.1)': '式~(3.1)',
        'Theorems~2 and~7 and Appendix~A': '定理~2 和~7 及附录~A',
        'Lemma~5.2': '引理~5.2',
        'Lemmas~18 and~24': '引理~18 和~24',
        'Section~3.1, Algorithm~1 and Theorem~6': '第~3.1 节、算法~1 及定理~6',
        'Theorem~5.1': '定理~5.1',
        'Section~2': '第~2 节',
        'Section~1.1, Equations~(1.13)--(1.15)': '第~1.1 节，式~(1.13)--(1.15)',
        'Section~2.3 of the arXiv version': 'arXiv 版第~2.3 节',
        'Lemma~4.1': '引理~4.1',
        'Definition~1.1': '定义~1.1',
        'Section~1.1': '第~1.1 节',
        'Sections~6.3--6.4': '第~6.3--6.4 节',
    }
    cites = re.compile(r"\\cite\[([^\]]*)\]\{([^{}]+)\}")
    if [(locators.get(" ".join(x.split())), k) for x, k in cites.findall(source)] != cites.findall(translated):
        raise ValueError("Switch citation locator changed")
    table = re.compile(r"\\begin\{tabular\}(.*?)\\end\{tabular\}", re.S)
    terms = {
        "Internal graph": "内部图", "Extra column": "附加列", "Row sum at $i$": "第 $i$ 行的行和",
        "Empty": "空图", "None": "无", "A single edge": "单条边", "A path": "道",
        "A triangle": "三角形", " (sum $2$)": "（列和为 $2$）", " (sum $1$)": "（列和为 $1$）",
    }
    rows = [" ".join(x.split()) for x in table.findall(source)]
    for key, value in terms.items():
        rows = [x.replace(key, value) for x in rows]
    if rows != [" ".join(x.split()) for x in table.findall(translated)]:
        raise ValueError("Triple encoding table changed")
    # Restore the English article in these two subscripts only after checking the relation.
    return translated.replace(
        r"G'\text{ 交换相邻于 }G", r"G'\text{ a switch neighbor of }G"
    ).replace(r"H\text{ 交换相邻于 }G", r"H\text{ is a switch neighbor of }G")


def tensor_labels(source, translated):
    """0251. Keep quantifiers, directions, slot labels and bare stage numbers."""
    labels = {
        'gates': '个门',
        'depth': '的深度',
        'if $L,R$ are monomial of width $|A|$': '若 $L,R$ 均为宽度 $|A|$ 的单项矩阵',
        'if $|A|=|B|$': '若 $|A|=|B|$',
        'for every ': '对每个 ',
        'for every used pattern ': '对用到的每个模式 ',
        'for all $r$ and all ': '对所有 $r$ 及所有 ',
        'on each pair ': '作用于每一对 ',
        'to': '到',
        'for some ': '对某个 ',
    }
    notes = re.compile(r"\\(text|hbox)\{([^{}]*)\}")
    if [(kind, labels.get(x)) for kind, x in notes.findall(source)] != notes.findall(translated):
        raise ValueError("Tensor conditions, quantifiers or units changed")
    figures = {
        'gather $P_t$': '汇集 $P_t$',
        '$J$: $k_i$ copies of each $A_i$': '$J$ 中各有 $k_i$ 份 $A_i$',
        'scatter $P_t^{-1}$': '分发 $P_t^{-1}$',
        'Identity spectators may carry arbitrary data.': '恒等块中不参与运算的连线可携带任意数据。',
        'Every wire outside the called tuples is fixed after scattering.': '分发后，被调用的各元组之外的每条连线均保持不动。',
        'early $\\mathcal E$': '前段 $\\mathcal E$',
        '{middle}': '{中段}',
        'tail $\\mathcal B$': '尾段 $\\mathcal B$',
        'support of $\\widehat R-I$': '$\\widehat R-I$ 的支集',
        '$Y_1$ on $j=j_0$': '$Y_1$ 作用于 $j=j_0$',
        '$Y_2$ on $i=i_0$': '$Y_2$ 作用于 $i=i_0$',
        'shared coordinate $(i_0,j_0)$': '共用坐标 $(i_0,j_0)$',
    }
    diagrams = TIKZ.findall(source)
    for before, after in figures.items():
        diagrams = [s.replace(before, after) for s in diagrams]
    if diagrams != TIKZ.findall(translated):
        raise ValueError("Tensor labels, ports or diagrams changed")
    tables = re.compile(r"\\begin\{tabular\}(.*?)\\end\{tabular\}", re.S)
    header = "Stage & $Y$ list & $X$ list"
    zh_header = "阶段 & $Y$ 序列 & $X$ 序列"
    rows = [" ".join(x.split()).replace(header, zh_header) for x in tables.findall(source)]
    if rows != [" ".join(x.split()) for x in tables.findall(translated)]:
        raise ValueError("Pivot stages, bases or determinants changed")


def fourier_annotations(source, translated):
    """0250. Preserve order of the updates, gate roles, endpoints and cost units."""
    labels = {
        ' neighbors ': ' 相邻于 ',
        'row': '行',
        'update': '更新',
        'gate grouping': '门的分组',
        'one gate per target and its side wires': '每个目标与其侧连线共用一个门',
        'one gate on the targets and center': '所有目标与中心共用一个门',
        'one gate per source and its side wires': '每个源与其侧连线共用一个门',
        'one gate on the sources and center': '所有源与中心共用一个门',
        'physical wires touched': '所涉及的物理连线',
        'label before tensoring with ': '作张量积前的标号，另一因子为 ',
        'side': '侧连线',
        'center': '中心连线',
        'wire and edge': '连线与边',
        'orthogonal residual': '正交余空间',
        '(each)': '（各自）',
        'auxiliary': '辅助连线',
        ' gates': ' 个门',
        ' depth': ' 的深度',
        'the number of coordinates in preceding blocks': '排在前面的各块的坐标总数',
    }
    for key, name in (("source", "源"), ("last", "最后一次"), ("sink", "汇"), ("in", "输入")):
        translated = translated.replace(r"\text{" + name + "}", r"\mathrm{" + key + "}")
    text = re.compile(r"\\text\{([^{}]*)\}")
    if [labels.get(x) for x in text.findall(source)] != text.findall(translated):
        raise ValueError("Fourier network labels or cost units changed")
    for en, zh in labels.items():
        translated = translated.replace(r"\text{" + zh + "}", r"\text{" + en + "}")
    return translated


def liveness_picture(source, translated):
    """0249. Match labels and their formulas without changing diagram geometry."""
    labels = (
        ('incoming\\\\family', '入边族'),
        ('outgoing\\\\family', '出边族'),
        ('sandwich\\\\by $P_0$', '用 $P_0$\\\\夹乘'),
        ('idempotent $e\\in\\D{4}$', '幂等元 $e\\in\\D{4}$'),
        ('glue', '粘合'),
        ('connector in $e\\id_4e$', '$e\\id_4e$ 中的连接图'),
        ('retain and\\\\renumber', '保留并\\\\重编号'),
        ('$x$ and $p(x)$ share a number;\\\\right $4=p(2)$ becomes $2$', '$x$ 与 $p(x)$ 同号\\\\右侧 $4=p(2)$ 改为 $2$'),
        ('Active slot', '启用的槽位'),
        ('Unused slot', '未用的槽位'),
        ('fresh leaf', '新叶子'),
        ('source cell', '源带格'),
        ('target cell', '目标带格'),
        ('glued local cell wirings,\\\\each fixed by its symbol', '将各带格的局部接线粘合\\\\每个带格的接线由其符号确定'),
        ('contract paths;\\\\same endpoints', '收缩路径\\\\端点不变'),
        ('test-port part of the\\\\product of cell matchings', '带格匹配的乘积中\\\\测试端口所在的部分'),
    )
    for en, zh in labels:
        en, zh = "{" + en + "}", "{" + zh + "}"
        if source.count(en) != translated.count(zh):
            raise ValueError("liveness diagram label changed")
        source = source.replace(en, zh)
    # Detect swaps of the endpoints even if the set of labels is the same.
    if TIKZ.findall(source) != TIKZ.findall(translated):
        raise ValueError("liveness diagram or endpoints changed")
    return source, translated


def liveness_annotations(source, translated):
    """Check the support predicates, definedness and both directions on each side."""
    pairs = (
        ('\\text{there exists }y\\in H\\text{ with }', '\\text{存在 }y\\in H\\text{ 使得 }'),
        ('\\text{$a$ does not pair left $i$ with right $i$}', '\\text{$a$ 未将左侧 $i$ 与右侧 $i$ 配对}'),
        ('\\text{for every $a\\in\\D{m}$ supported in $J$}', '\\text{对每个 $a\\in\\D{m}$（支集包含于 $J$）}'),
        ('\\text{hence}', '\\text{从而}'),
        ('\\text{undefined}', '\\text{未定义}'),
        ('\\text{side of the cell}', '\\text{带格的侧边}'),
        ('\\text{ lane}', '\\text{ 通道}'),
        ('\\text{left}', '\\text{左侧}'),
        ('\\text{right}', '\\text{右侧}'),
        ('\\text{outgoing tip}', '\\text{出端}'),
        ('\\text{incoming tip}', '\\text{入端}'),
    )
    for en, zh in pairs:
        if source.count(en) != translated.count(zh):
            raise ValueError("liveness predicate or port label changed")
        translated = translated.replace(zh, en)
    # The lanes are dual, so a multiset comparison alone would miss a reversal.
    labels = re.compile(r"\\text\{(?:[^{}]|\{[^{}]*\})*\}")
    if labels.findall(source) != labels.findall(translated):
        raise ValueError("liveness predicate or lane order changed")
    return translated


def missing_predicate(source, translated):
    """0248. Match the missing-loop predicate with its class and sign."""
    original = r"xU_e^\sigma(z)x\text{ fails for }x\in C," + "\n" + r"       \text{ where }C\subseteq D^\sigma"
    chinese = r"xU_e^\sigma(z)x\text{ 对所有 }x\in C\text{ 均不成立}," + "\n" + r"       \text{ 其中 }C\subseteq D^\sigma"
    if source.count(original) != 1 or translated.count(chinese) != 1:
        raise ValueError("missing loop predicate or sign changed")
    return translated.replace(chinese, original)


def superstring_annotations(source, translated):
    """0247. Keep the blocked word, containing text and suffix in order."""
    pairs = [(r"\text{blocked occurrences of }s\text{ in }T",
              r"\text{词 }s\text{ 在 }T\text{ 中受阻的出现}"),
             (r"r\text{ ends in }s", r"r\text{ 的后缀为 }s"),
             (r"\text{when a baseline exists}", r"\text{当基准层存在时}")]
    for en, zh in pairs:
        if source.count(en) != translated.count(zh):
            raise ValueError("blocked occurrence, suffix or baseline condition changed")
        translated = translated.replace(zh, en)
    return translated


def superstring_picture(source, translated):
    """0247. Match labels on arrows and the ordered list in the foreach loop."""
    pairs = [("start $x$", "起点 $x$"), ("end $e$", "终点 $e$"),
             ("start", "起点"), ("end", "终点"), ("up", "上行"), ("down", "下行"),
             ("1/top,4/middle,7/bottom", "1/顶层,4/中层,7/底层"),
             ("$K$ up steps", "$K$ 步上行"),
             (r"retain selected link\\cost at most $kp$", r"保留选定的连接\\代价至多为 $kp$"),
             (r"round trip\\cost at most $q$", r"往返\\代价至多为 $q$")]
    for en, zh in pairs:
        en, zh = "{" + en + "}", "{" + zh + "}"
        if source.count(en) != translated.count(zh):
            raise ValueError("ordered layer, direction or link cost changed")
        source = source.replace(en, zh)
    return source, translated


def grading_titles(source, translated):
    """Check the journal and preprint variants of the Kane title separately."""
    if r"\bibitem{Kane2011}" not in source:
        return translated
    journal = "译名《$d$ 次多项式阈值函数的高斯表面积与噪声敏感度》。"
    preprint = "预印本题名为《$d$ 次多项式的高斯表面积与噪声敏感度》。"
    titles = re.findall(r"\\emph\{([^{}]+)\}", source)
    if (len(titles) != 2 or any("degree-$d$" not in title for title in titles)
            or not translated.rstrip().endswith("\n" + journal + preprint)):
        raise ValueError("journal or preprint title changed")
    return translated.rstrip()[:-len(preprint)]


def grading_annotations(source, translated):
    """0246. Match the law and the directions of the two vanishing conditions."""
    mapping = {" uniform on ": " 均匀分布于 ", "and hence": "因而",
               "if ": "若 ", "whenever ": "只要 "}
    parts = re.compile(r"\\text\{([^{}]*)\}")
    if [mapping.get(x) for x in parts.findall(source)] != parts.findall(translated):
        raise ValueError("grading condition or marginal changed")
    for eng, chn in mapping.items():
        translated = translated.replace(r"\text{" + chn + "}", r"\text{" + eng + "}")
    return translated


def matching_annotations(source, translated):
    parts = re.compile(r"\\text\{([^{}]*)\}")
    if [MATCHING_ANNOTATIONS.get(x) for x in parts.findall(source)] != parts.findall(translated):
        raise ValueError("matching table, parity or degree qualification changed")
    for eng, chn in MATCHING_ANNOTATIONS.items():
        translated = translated.replace(r"\text{" + chn + "}", r"\text{" + eng + "}")
    return translated


def threshold_annotations(source, translated):
    parts = re.compile(r"\\text\{([^{}]*)\}")
    if [THRESHOLD_ANNOTATIONS.get(x) for x in parts.findall(source)] != parts.findall(translated):
        raise ValueError("threshold sum, test or condition changed")
    for eng, chn in THRESHOLD_ANNOTATIONS.items():
        translated = translated.replace(r"\text{" + chn + "}", r"\text{" + eng + "}")
    return translated


def coefficient_tables(source, translated):
    """Compare the complete two-part headers, rules and every raw row."""
    def extract(text):
        tables = re.findall(r"\\begin\{longtable\}(.*?)\\end\{longtable\}", text, re.S)
        result = []
        for table in tables:
            if table.count(r"\toprule") != 2 or table.count(r"\endfoot") != 1:
                raise ValueError("missing coefficient table header or footer")
            body = table[table.index(r"\toprule"):]
            head, data = body.split(r"\endfoot")
            result.append((re.sub(r"\s+", "", head), tuple(data.strip().splitlines())))
        return result

    expected = extract(source)
    actual = extract(translated.replace("端点与分点", "Endpoints and splits"))
    if [len(rows) for head, rows in expected] != [14, 21] or expected != actual:
        raise ValueError("coefficient table header, signs, splits, scale or data changed")


def recovery_annotations(source, translated):
    parts = re.compile(r"\\text\{([^{}]*)\}")
    for eng, chn in RECOVERY_CLAUSES:
        if eng in source or chn in translated:
            if source.count(eng) != translated.count(chn):
                raise ValueError("recovery clause or index changed")
            translated = translated.replace(chn, eng)
        source = source.replace(eng, "")
    rest = translated
    for eng, _ in RECOVERY_CLAUSES:
        rest = rest.replace(eng, "")
    if [RECOVERY_ANNOTATIONS.get(x) for x in parts.findall(source)] != parts.findall(rest):
        raise ValueError("recovery index sets, cases or qualifications")
    for eng, chn in RECOVERY_ANNOTATIONS.items():
        translated = translated.replace(r"\text{" + chn + "}", r"\text{" + eng + "}")
    return translated


def features(s):
    # 0242. This annotation is itself the time inequality in the set
    # comprehension. Keep the relation along with its two operands.
    for phrase in (r"\(x\) is scheduled at or before \(a\)", r"\(x\) 的调度时刻不晚于 \(a\)"):
        s = s.replace(r"\text{" + phrase + "}", r"\text{\operatorname{time}(x)\le a}")
    s = s.replace(r"\text{单指标情形}", r"\text{for a singleton}")
    s = s.replace(r"\text{其他情形}", r"\text{otherwise}")
    # 0241 labels attached to paths (without a standalone \node).
    for zh, en in (
            (r"\text{ 对第 $j$ 层的每个顶点 }", r"\text{ for every level-$j$ vertex }"),
            (r"\text{次数 }", r"\text{degree }"),
            (r"\text{ 的部分，取自 }", r"\text{ part of }"),
            (r"\text{ 在层次 }", r"\text{ at level }"),
            (r"\text{ 被占用}", r"\text{ occupied}"),
            (r"\text{ 为强制选取的非叶顶点}", r"\text{ forced nonleaf}"),
            (r"\text{额外的叶 }", r"\text{extra leaves }"),
            (r"\text{ 合法的根}", r"\text{ valid root}"),
            (r"\text{强制标号}", r"\text{forced labels}"),
            (r"\text{合法，层次为 }", r"\text{valid at level }"),
            (r"\text{ 合法}", r"\text{ valid}"),
            (r"\text{合法的强制标号}", r"\text{valid forced labels}"),
            (r"\text{当 }", r"\text{when }"),
            (r"{对隐藏比特取平均}", r"{average hidden bits}"),
            (r"{$2^b$ 个选定的叶子（图示 $b=3$）}", r"{$2^b$ selected leaves ($b=3$ shown)}"),
            (r"{中间一半的平台上 $V_I=V_G$}", r"{middle-half plateau: $V_I=V_G$}")):
        s = s.replace(zh, en)
    # 0237: English/Chinese words in edges and math annotations, retaining every endpoint and formula.
    for zh, en in (
        (r"\text{对每个与 \(U\) 相接的箱}", r"\text{for every bin with a \(U\)-contact}"),
        (r"\text{为普通弧}", r"{\rm ordinary}"),
        (r"\text{各次剥离}", r"{\rm peels}"),
        (r"\text{ 为环流}", r"\text{ a circulation}"),
        (r"\text{ 是边 }e\text{ 的当前副本}", r"\text{ a current copy of }e"),
        (r"node[above left] {空} (cz1)", r"node[above left] {null} (cz1)"),
        (r"{限制到 Steiner 子树，\\消去度为二的顶点} (4.5,-2.45)",
         r"{Steiner restriction and\\degree-two suppression} (4.5,-2.45)"),
        (r"{实际汇弧容量 $16u(d_i)$}", r"{true sink capacity $16u(d_i)$}"),
        (r"{回流量 $z$，目标函数 $-W\log(T-z)$, $T=16b$}",
         r"{return flow $z$; objective $-W\log(T-z)$, $T=16b$}"),
        (r"{缓存流量\\达到 $8u(d)$}", r"{cached flow\\reaches $8u(d)$}"),
    ):
        s = s.replace(zh, en)
    # 0236: distinguish the two parity conditions and logical connectives.
    if r"\substack" in s:
        for var in ("j", "k"):
            for cn, en in (("为奇数", "odd"), ("为偶数", "even")):
                s = s.replace(var + r"\ \text{" + cn + "}", var + r"\ {\rm " + en + "}")
    if "Y_0>0" in s and "Y_1>0" in s and "Y_2>0" in s:
        for word, op in (("or", r"\lor"), ("或", r"\lor"), ("and", r"\land"), ("且", r"\land")):
            s = s.replace(r"\hbox{" + word + "}", r"\hbox{}" + op + "{}")
    if "L(m)" in s and "R(m,s)" in s:
        s = s.replace(r"L(m)\text{ 的下界}", r"\text{lower bound for }L(m)")
        s = s.replace(r"R(m,s)\text{ 的上界}", r"\text{upper bound for }R(m,s)")
        for word in ("lower bound for ", "upper bound for "):
            s = s.replace(r"\text{" + word + "}", r"\text{}\operatorname{" + word.replace(" ", "") + "}")
    if r"B(\eta m_D)" in s:
        s = s.replace(r"\text{区间下界}", r"\text{interval lower bound}")
        s = s.replace(r"\text{interval lower bound}", r"\text{}\operatorname{intervalLowerBound}")
    # 0234: a tree path predicate and incidence at an endpoint.
    s = s.replace(r"\text{对每条从根到叶的路径 $\pi$（在 $T^\sigma$ 中）}",
                  r"\text{for every root-to-leaf path $\pi$ in $T^\sigma$}")
    s = s.replace(r"v\text{ 是 }e\text{ 的一个端点}", r"v\text{ is an endpoint of }e")
    # 0233: the normalized SDP, gap and uniform parameter law.
    s = s.replace(r"\theta\ \text{均匀取自}\ T", r"\theta\ \mathrm{uniform\ on}\ T")
    s = s.replace(r"\text{间隙}\gtrsim", r"\mathrm{gap}\gtrsim")
    s = s.replace(r"d\text{ 为负型半度量}", r"d\text{ is a negative-type semimetric}")
    # 0232: edge captions in the conditional-kernel diagram and prose
    # under the expectation and probability signs.
    s = s.replace('node[above,font=\\scriptsize]\n  {略去 $\\sigma$}', 'node[above,font=\\scriptsize]\n  {forget $\\sigma$}')
    s = s.replace('{振幅响应} (amplitude.north)', '{amplitude response} (amplitude.north)')
    s = s.replace('{带符号宽度} (width.north)', '{signed width} (width.north)')
    s = s.replace('\\E_{\\text{其他噪声}}', '\\E_{\\rm other\\ noises}')
    s = s.replace('\\E^{i\\ \\text{均匀选取且共用}}', '\\E^{i\\ {\\rm uniform\\ shared}}')
    s = s.replace('i\\ \\text{均匀取自}\\ I_j', 'i\\ {\\rm uniform\\ in}\\ I_j')
    s = s.replace('i\\ \\text{共用}', 'i\\ {\\rm shared}')
    # 0232: translate the article in each predicate without losing a variable.
    s = s.replace(r"(i,j)\text{ 不是符号为 }s\text{ 的标记型问题}", r"(i,j)\text{ is not a tag of sign }s")
    s = s.replace(r"i\text{ 不是独裁型问题}", r"i\text{ is not a dictator}")
    s = s.replace(r"x\text{ 落在有标记的单元内}", r"x\text{ lies in a marked cell}")
    # 0231: only the axis description changes alongside the same variable.
    s = s.replace("node[right] {关于 $z-i$ 的阶};", "node[right] {order in $z-i$};")
    # 0230: keep the letters and set bound fixed when translating the
    # word predicate. Inline TikZ edge labels are separate from \node.
    s = s.replace(r"w\text{ 是字母表 }[n]\text{ 上的字}", r"w\text{ is a word on }[n]")
    s = s.replace(r"node[above] {显式有理数矩阵元，$d\le2ns^2$}",
                  r"node[above] {explicit rational entries; $d\le2ns^2$}")
    s = s.replace(r"node[above] {路径} (paths)", r"node[above] {paths} (paths)")
    s = s.replace(r"node[above] {字的积分} (series)", r"node[above] {word integrals} (series)")
    # 0226–0228: match the inline arrow label, possessive and hyphenated
    # prose, and translated qualifiers in the summation limits.
    s = s.replace(r"node[midway,right=3pt] {公共前缀}", r"node[midway,right=3pt] {common prefix}")
    s = s.replace(r"\text{该单元格中的项小于 }t", r"\text{the cell's entry is less than }t")
    s = s.replace(r"vv'\text{ 沿坐标轴相邻}", r"vv'\text{ axis-neighbors}")
    s = s.replace(r"v\text{ 为行}", r"v\text{ is a row}").replace(r"v\text{ 为列}", r"v\text{ is a column}")
    s = s.replace(r"\sum_{v\text{ 为根}}|\delta_v|", r"\sum_{v\text{ a root}}|\delta_v|")
    s = s.replace(r"\sigma\text{ 处于给定深度}", r"\sigma\text{ at a fixed depth}")
    for key, zh in (("small", "为小单元格"), ("free", "为自由单元格")):
        for form in (r"\mathrm{" + key + "}", r"{\rm " + key + "}"):
            s = s.replace(r"s\ " + form, r"s\ \text{" + zh + "}")
    # 0223–0225: the English article "a" in these predicates is prose.
    s = s.replace(r"M\text{ 是 }G\text{ 的完美匹配}", r"M\text{ is a perfect matching of }G")
    s = s.replace(r"xy\text{ 是标号为 }l\text{ 的实边}", r"xy\text{ is a real edge with label }l")
    s = s.replace(r"M\text{ 为匹配且 }", r"M\text{ is a matching and }")
    s = s.replace(r"p\text{ 是 }\mathcal M(G)\text{ 上的概率分布}", r"p\text{ is a probability law on }\mathcal M(G)")
    s = s.replace(r"p\text{ 为 }\mathcal M\text{ 上的概率分布}", r"p\text{ a probability law on }\mathcal M")
    for partition in (r"\mathcal P", r"\mathcal D_i"):
        s = s.replace(r"\text{若 \(A\) 切分 \(" + partition + r"\) 的一个分部}",
                      r"\text{if \(A\) cuts a part of \(" + partition + r"\)}")
    s = s.replace(r"--node[above] {扩张}", r"--node[above] {expand}")
    s = s.replace(r"i\text{ a side}", r"i\text{ 为侧指标}")
    s = s.replace(r"\text{有主导子节点}", r"\text{a dominant child}")
    s = s.replace(r"\text{ 为闭集}", r"\text{ a flat}")
    s = s.replace(r"\text{$d$ 在某个满足 }p_{b-1}<\eta\text{ 的步骤退出}", r"\text{$d$ exits at a step with }p_{b-1}<\eta")
    s = s.replace(r"\text{通常步骤中守卫比特的状态}", r"\text{ordinary guard-bit status}")
    s = s.replace(r"\text{含有该文字且大小为 $u$ 的活动新增子句}", r"\text{active added size-$u$ clauses containing this literal}")
    s = s.replace(r"\text{走分支 $1$ 且处理大小 }", r"\text{branch-$1$ steps processing size }")
    s = s.replace(r"\one_{\text{良好}}", r"\one_{\mathrm{good}}")
    s = s.replace(r"\Pr[\text{非良好}]", r"\Pr[\mathrm{not\ good}]")
    if "(middlebase)" in s and "(guarded)" in s:
        s = s.replace("{加入并取闭包}", "{adjoin and close}").replace("{层 $(b", "{layer $(b")
        s = s.replace(r"\\接受 $A_", r"\\accept $A_")
    s = s.replace(r"完整记录生成的 $\sigma$ 代数", r"完整记录生成的 sigma 代数")
    if "(simulate)" in s and "(suffix)" in s:
        for translation, source in (
                (r"规范的 $(n,k,d)$\\请求计数器 $t$", r"Canonical $(n,k,d)$\\Request counter $t$"),
                (r"模拟构造器 $P$\\转移次数上限\\$g(t)$ 次", r"Capped simulation\\of constructor $P$\\$g(t)$ transitions"),
                ("用标号 $1$ 服务", "Serve with label $1$"),
                (r"构造完成的表\\及参数", r"Completed table\\and parameters"),
                (r"首次成功时\\激活\\此后成功时\\推进状态", r"First success:\\activate\\Later successes:\\advance state"),
                (r"保留后缀状态\\供下个请求使用。", r"Retain suffix state\\for the next request."),
                (r"首次成功时刻\\$t_*=2^{T_P}-1$。", r"First success:\\$t_*=2^{T_P}-1$."),
                (r"尚未\\停机", r"not\\halted"), ("已停机", "halted")):
            s = s.replace(translation, source)
    if "(fallback)" in s and "(shadow)" in s:
        for translation, source in (
                ("固定的原始时期", "Fixed raw epoch"),
                (r"确定性过滤器\\在整个 $E$ 内运行", r"Deterministic filter\\runs throughout $E$"),
                ("完整保留字", "Full kept word"),
                (r"虚拟查表模式\\ $w_E$ 的前缀", r"Virtual table mode\\prefix of $w_E$"),
                (r"完整查表影子副本\\在 $w_E$ 上成本为 $V_E$", r"Full table shadow\\on $w_E$; cost $V_E$"),
                (r"标记备用方案\\余下成本", r"Marking fallback\\remaining cost"),
                (r"发生切换意味着\\$V_E\ge(M+1)\delta\ge F$。", r"A switch implies\\$V_E\ge(M+1)\delta\ge F$."),
                ("保留的请求", "kept requests"), (r"切换前\\比特相同", r"same bits\\before switch"),
                (r"第 $M+1$ 次\\正长度移动后", r"after positive\\move $M+1$"),
                (r"切换后的\\原始请求", r"raw requests\\after switch")):
            s = s.replace(translation, source)
    # 0219: retain exact labels for posterior updates, switch directions and permutations.
    s = s.replace(r"\xrightarrow{\text{滤波}}", r"\xrightarrow{\mathrm{filtering}}")
    s = s.replace(r"\xrightarrow{\text{漂移}}", r"\xrightarrow{\mathrm{drift}}")
    for first, second in (("I", "II"), ("II", "I")):
        s = s.replace(r"\text{ 时从 "+first+" 切换到 "+second+"}", r"\text{ is an "+first+"-to-"+second+" switch}")
        s = s.replace(r"\text{存在主导子节点且所用规则为 "+first+"}", r"\text{a dominant child exists and the rule is "+first+"}")
    s = s.replace(r"\pi\text{ 为 }[k]\text{ 的置换}",r"\pi\text{ a permutation of }[k]")
    # The effective-class restriction is a mathematical condition. Use
    # the same token for its two renderings, never drop this annotation.
    s = s.replace(r"\text{有效}", r"\mathrm{effective}")
    s = s.replace(r"\text{尾}", r"\mathrm{tails}")
    s = s.replace(r"\text{直线}", r"\mathrm{line}")
    s = s.replace(r"\text{纤维中的直线}", r"\text{fiber line}")
    s = s.replace(r"(u,v)\ \text{已配对}", r"(u,v)\ {\rm paired}")
    s = s.replace(r"l\ \text{被保留}", r"l\ \mathrm{retained}")
    s = s.replace(r"u\text{ 为一片叶}", r"u\text{ a leaf}")
    s = s.replace(r"\text{半径平方截断}", r"\text{squared-radius caps}")
    s = s.replace(r"\text{为坏素除子}", r"{\rm bad}")
    s = s.replace(r"\text{对所有整单参数子群 }", r"\text{for all integral one-parameter subgroups }")
    s = s.replace(r"\text{ 上除某个真代数子集外成立}",r"\text{ off a proper algebraic subset}")
    s = s.replace(r"\mathrm{\text{有限}}",r"\mathrm{finite}")
    s = s.replace(r"D\text{ 为 }f_0^*P\text{ 的一个分支}",r"D\text{ a component of }f_0^*P")
    # A line break followed by [2pt] is not a display delimiter.
    s = re.sub(r"\\\\\[(\d+(?:\.\d+)?pt)\]", r"\\\\", s)
    # A TeX line break followed immediately by inline math is not an escaped dollar.
    s = re.sub(r"(?<!\\)\\\\(?=\$)", lambda m: m.group() + " ", s)
    s = s.replace(r"\text{起作用}",r"\mathrm{active}")
    s = s.replace(r"\lambda\text{ 为 }H\text{ 的优势权}",r"\lambda\text{ a dominant weight of }H")
    s = s.replace(r"\text{ 在 }S'\text{ 上伪有效}",r"\text{ is pseudo-effective on }S'")
    s = s.replace(r"\text{ 在 }S\text{ 上为双有理的}",r"\text{ is birational on }S")
    s = s.replace(r"\text{带标记}",r"\mathrm{marked}")
    s = s.replace(r"\text{带标记}",r"\mathrm{marked}")
    s = s.replace(r"\text{对投影到标记 }P\text{ 的每一行}", r"\text{for every row projecting to a mark }P")
    s = s.replace(r"\text{对满足 }c=0\text{ 的每一行}",r"\text{for every row with }c=0")
    s = s.replace(r"\text{对如下严格变换标记，其在 }F\text{ 上对应的素除子不包含于 }\Sigma",r"\text{at marks strict over primes of }F\text{ outside }\Sigma")
    s = s.replace(r"\text{ 关于细分次齐次}", r"\text{ fine-homogeneous}")
    s = s.replace(r"\text{其中素除子 }",r"\text{for a prime }")
    s = s.replace(r"\text{典范覆盖情形}",r"\text{canonical-cover case}")
    s = s.replace(r"\text{带符号的挠子情形}",r"\text{signed-torsor case}")
    s = s.replace(r"\text{ 为连通有限平展覆盖}",r"\text{ is a connected finite \'{e}tale cover}")
    s = s.replace(r"C\text{ 为 }\pi\text{ 的纤维}",r"C\text{ a }\pi\text{-fibre}")
    s = s.replace(r"\text{ 为光滑点}",r"\text{ a smooth point}")
    s = s.replace(r"\text{几乎处处成立于 }", r"\text{a.e. on }")
    s = s.replace(r"\text{ 是圆域}", r"\text{ is a circle domain}")
    s = s.replace(r"\text{ 在 }\partial D_{D_0}\text{ 的一个固定领形邻域上}",r"\text{ on a fixed collar of }\partial D_{D_0}")
    s = s.replace(r"\text{ 是单点集}", r"\text{ is a singleton}")
    s = s.replace(r"i\text{ 为既有标号}", r"i\text{ a prior label}")
    for locus in ("B", "G"):
        s = s.replace(r"\text{共同访问 }U\cap " + locus + r"\text{ 中的某点}",
                      r"\text{a common visit in }U\cap " + locus)
    s = s.replace(r"\text{一个光滑函数}", r"\text{a smooth function}")
    s = s.replace(r"\text{ 是有限极大点}", r"\text{ is a finite maximum}")
    s = s.replace(r"\text{ 是鞍点}", r"\text{ is a saddle}")
    s = s.replace(r"\text{ 为被占用的深度 }p\text{ 单元}", r"\text{ occupied depth-}p\text{ cells}")
    for side, text, source in (("above", "读取", "read"), ("below", "比特", "bit"), ("above", "扫描", "scan")):
        prefix = r"node[midway," + side + r",font=\footnotesize] {"
        s = s.replace(prefix + text + "};", prefix + source + "};")
    s = s.replace(r"node[midway,right=3pt,font=\scriptsize] {不透明调用时追加};",
                  r"node[midway,right=3pt,font=\scriptsize] {append on opaque call};")
    s = s.replace(r"node[above] {共享行 $r_0$}", r"node[above] {shared row $r_0$}")
    s = s.replace(r"node[below] {共享行 $r_1$}", r"node[below] {shared row $r_1$}")
    s = s.replace(r"{舍入与细分\\平行重复} (ugc);", r"{Rounding and subdivision;\\parallel repetition} (ugc);")
    s = s.replace("node[above, align=center] {矩阵界}", "node[above, align=center] {matrix bounds}")
    s = s.replace("node[above, align=center] {熵界}", "node[above, align=center] {entropy bound}")
    s = s.replace("node[right] {深度$/b$};", "node[right] {depth$/b$};")
    s = s.replace(r"\gamma\text{ 为单位线段}", r"\gamma\text{ a unit line segment}")
    s = s.replace(r"\text{存在单位测地线段 \(\gamma_x\) 经过 \(x\)}",
                  r"\text{there is a unit geodesic segment \(\gamma_x\) through \(x\)}")
    s = s.replace(r"p\text{ 分格中}",r"p\text{-bins}")
    s = s.replace(r"W_p\text{ 的底单元固定为 }z_p",r"W_p\text{ over a fixed }z_p")
    s = s.replace(r"p\text{ 条带，与给定的法向 }r",r"p\text{-strips meeting a normal }r")
    s = s.replace(r"\text{ 区间相交}",r"\text{-interval}")
    s = s.replace(r"s'\text{ 单元}",r"s'\text{-cell}")
    s = s.replace(r"Q\text{ 块}",r"Q\text{-block}")
    s = s.replace(r"\text{ 分格，坐标为 }",r"\text{-bin of }")
    s = s.replace(r"node[above] {\(X/h\) 的累积值};",r"node[above] {accumulated \(X/h\)};")
    s = s.replace(r"node[midway,right] {差值检测 \(\operatorname{skew}DT\)};",
                  r"node[midway,right] {difference detects \(\operatorname{skew}DT\)};")
    s = s.replace(r"\text{进入}",r"\mathrm{entry}").replace(r"\text{退出}",r"\mathrm{exit}")
    s = s.replace(r"\text{正则端点落在指定的底空间单元内}",
                  r"\text{regular endpoint in a specified base cell}")
    s = s.replace(r"\text{ 位于一个 }q\text{ 立方体内}",r"\text{ in a }q\text{-cube}")
    s = s.replace(r"I\text{ 为圆弧}",r"I\text{ a circle arc}")
    s = s.replace(r"p'\text{ 为 }p\text{ 的一个子区间}",r"p'\text{ a child of }p")
    s = s.replace(r"\text{在活动平台上}",r"\text{on a live plateau}")
    s = s.replace(r"\text{在静态平台上}",r"\text{on a static plateau}")
    s = s.replace(r"\text{在非例外跳跃处启动且发生中断的连续段}",
                  r"\text{nonexceptional-start runs that break}")
    s = s.replace(r"\text{若存在坏的标量层级}",r"\text{if a bad scalar level exists}")
    s = s.replace(r"z\text{ 为过渡端点}",r"z\text{ is a transition endpoint}")
    s = s.replace(r"node[midway,below=2pt] {中间段};",r"node[midway,below=2pt] {middle piece};")
    s = s.replace("node[right] {时间};","node[right] {time};")
    s = s.replace("node[above] {位置};","node[above] {position};")
    # 0156, Fig. 3: labels clear the two boundary lines. The marked
    # points and all line coordinates must still match the source.
    s = s.replace(r"node[above right=10pt and 3pt,inner sep=1pt] {\(b\)};",
                  r"node[right=4pt,above=1pt] {\(b\)};")
    s = s.replace(r"node[below left=10pt and 3pt,inner sep=1pt] {\(b'\)};",
                  r"node[left=4pt,below=1pt] {\(b'\)};")
    s = s.replace(r"\node[anchor=west,rotate=5.71,font=\scriptsize,inner sep=0pt] at (.6,.26) {父顶点中心线};",
                  r"\node[anchor=south west] at (.6,.15) {父顶点中心线};")
    # A line break may be followed immediately by inline math in a node.
    s = s.replace(r"\\\(",r"\\ \(")
    s = s.replace(r"\text{a fixed improvement below the time exponent \(s\) at one transition}",
                  r"\text{fixed improvement below the time exponent \(s\) at one transition}")
    s = s.replace(r"\text{gives a fixed improvement below \(\gamma\) for the diagram.}",
                  r"\text{gives fixed improvement below \(\gamma\) for the diagram.}")
    s = s.replace("node[above,text=black] {$C_t$ 处的位置};",
                  "node[above,text=black] {position at $C_t$};")
    # 0160: the standalone English articles and the possessive suffix
    # are prose. Keep every variable in and around these annotations.
    s = s.replace(r"\text{a pair with }", r"\text{pair with }")
    s = s.replace(r"\text{ on a quadratic branch}", r"\text{ on quadratic branch}")
    s = s.replace(r"\text{ belongs to its label's list}", r"\text{ belongs to its label list}")
    s = s.replace("node[above right] {抽样方向 $e'$};", "node[above right] {sampled direction $e'$};")
    s = s.replace("node[right,note] {质量较大}(h1);", "node[right,note] {larger mass}(h1);")
    s = s.replace(r"q\text{ a unit lattice cube}", r"q\text{ unit lattice cube}")
    s = s.replace(r"Q\text{ a }K^2\text{-cube}", r"Q\text{ }K^2\text{-cube}")
    s = s.replace(r"\hbox{at a leaf}", r"\hbox{在叶节点处}")
    s = s.replace(r"\hbox{for a good }", r"\hbox{for good }")
    s = s.replace(r"\text{ good off-wall in the same cell}", r"\text{ good off wall in the same cell}")
    s = s.replace(r"\mathrm{in\ the\ bin}", r"\text{在该分箱内}")
    s = s.replace(r"R\text{'s path}", r"R\text{ path}")
    # 0208: "a" is an article. Preserve the witness and the signed index set.
    for witness, sign in (("z", "-"), ("y", "+")):
        claim = rf"\text{{if ${witness}$ has a claim outside $I_{sign}$}}"
        s = s.replace(claim, claim.replace("has a claim", "has claim"))
    s = s.replace(r"\text{ has a claim outside }", r"\text{ has claim outside }")
    # 0209: the same article in two definitions of a dominion.
    for claim in (r"\text{ is a $J$-dominion in $H$ and }",
                  r"\text{ is a $Q$-dominion in the current arena }"):
        s = s.replace(claim, claim.replace("is a ", "is "))
    # 0210-0211: hyphenated prose within math, and recursion edge labels.
    s = s.replace(r"\text{there is a Max strategy }",r"\text{there is Max strategy }")
    for word in (r"\text{ is energy-winning in }",r"\text{lower-bound rows}",r"\text{upper-bound rows}"):
        s = s.replace(word, word.replace("-", " "))
    s = s.replace(r"{一次主调用\\未放大}", r"{one main call\\unamplified}")
    s = s.replace(r"{放大后的\\调用}", r"{amplified\\calls}")
    # 0212-0213: articles in English annotations and the two edge labels.
    for claim in (r"\text{ contains a marked child}",
                  r"\text{$M$ lies in a good row fiber for some $A$}",
                  r"\text{a slot at }"):
        s = s.replace(claim, claim.replace("a ", "", 1))
    s = s.replace("{新随机带}(own.north);", "{fresh tape}(own.north);")
    s = s.replace("{新随机带}(call.north);", "{fresh tape}(call.north);")
    s = s.replace(r"\text{ is three-colorable}", r"\text{ is three colorable}")
    s = s.replace("node[above] {拉回} node[below] {零长度连线} (target);",
                  "node[above] {pullback} node[below] {zero-length link} (target);")
    s = s.replace("node[left] {求值} (seval);", "node[left] {evaluate} (seval);")
    s = s.replace("node[right] {求值} (teval);", "node[right] {evaluate} (teval);")
    # 0213 Fig. 2: keep the separator on the middle edge and clear of c_2.
    s = s.replace(r"\draw[dashed,gray] (6.10,-0.9) -- (6.10,1.1);",
                  r"\draw[dashed,gray] (5.7,-0.9) -- (5.7,1.1);")
    # 0215-0216: articles in three formulas involving contexts and blocks.
    for note in (r"\text{ a GROUP context}", r"\text{ambient triples at a fixed $X$ block}",
                 r"\text{for distinct triples sharing a block}"):
        s = s.replace(note, note.replace("a ", "", 1))
    # 0217 Fig. 2: translate the labels in the picture without removing
    # any geometry, port identifiers, indices, or weights.
    if r"\begin{picture}(460,202)" in s:
        for zh, en in (("颜色 1", "color 1:"), ("颜色 2", "color 2:"),
                       ("3 行", "3 rows"), ("3 列", "3 columns"),
                       ("共享的", "shared main"), ("主行", "row"), ("主列", "column"),
                       ("门 1 的行", "gate 1 row"), ("门 2 的行", "gate 2 row"),
                       ("门 1 的列", "gate 1 column"), ("门 2 的列", "gate 2 column")):
            s = s.replace(zh, en)
    s = s.replace(r"{中国剩余\\地址映射}", r"{Chinese-remainder\\address map}")
    s = s.replace(r"{高斯重采样\\和啁啾}", r"{Gaussian resampling\\and chirps}")
    s = s.replace(r"{末坐标的\\相位扭转}", r"{last-coordinate\\phase twist}")
    # 0169, Fig. 2 has three labels inside draw paths.
    s = s.replace('{先前的键稳定}', '{stable earlier keys}')
    s = s.replace('{$y_n(t)$：选择函数 $i$ 成功\\\\排除先前的子节点}', '{$y_n(t)$: selector $i$ succeeds\\\\earlier children rejected}')
    s = s.replace('{$x$：$M-1$ 个选择函数全为零\\\\作默认选择}', '{$x$: all $M-1$ selectors vanish\\\\default choice}')
    s = s.replace(r"\text{ 为游程}", r"\text{ a run}")
    s = s.replace(r"\text{几乎处处。}", r"\text{a.e.}")
    # Labels attached to the summation indices in 0171.
    for zh, en in (
        (r"I\text{ 为求和单元}", r"I\text{ a summation cell}"),
        (r"I'\text{ 是 }I\text{ 的子节点。}", r"I'\text{ is a child of }I."),
        (r"J\text{ 为标号对出生根}", r"J\text{ pair-birth root}"),
        (r"\text{为活动单元}", r"\mathrm{active}"),
        (r"\text{为当前组}", r"\mathrm{current}"),
        (r"\text{对应于}", r"\mathrm{relevant\ to}"),
        (r"\text{用于}", r"\mathrm{used\ at}"),
        (r"\text{长为指定值}", r"\mathrm{at\ a\ fixed\ length}"),
        (r"\text{位于其包中}", r"\mathrm{in\ its\ hull}"),
        (r"\text{匹配于}", r"{\rm matched\ at}"),
        (r"\text{已使用}", r"{\rm used}"),
        (r"\text{为核心模式}", r"{\rm core}"),
        (r"{\text{顶单元}}", r"{\rm tops}"),
        (r"\text{已选}", r"\mathrm{selected}"),
        (r"\text{为核心且属于}", r"\mathrm{core\ in}"),
        (r"\text{为核心}", r"\mathrm{core}"),
        (r"\text{被使用}", r"\mathrm{used}"),
        (r"\text{属于该三元组}", r"\mathrm{in\ the\ triple}"),
        (r"\text{构型}", r"\mathrm{configurations}"),
        (r"\text{对核心角色}", r"\text{for a core role}"),
        (r"\text{对侧项角色}", r"\text{for a side role}"),
        (r"I\text{ 处的主贡献}", r"\text{principal contribution at }I"),
    ):
        s = s.replace(zh, en)
    s = s.replace(r"\text{ 拓扑收敛，所取固定闭环域包含 }S", r"\text{ on a fixed closed annulus containing }S")
    s = s.replace(r"\text{在 }r_f\text{ 之前首次失去该性质}", r"\text{a first loss before }r_f")
    s = s.replace(r"\text{只要 $u,v$ 属于同一个袋}", r"\text{whenever $u,v$ belong to a common bag}")
    s = s.replace(r"\text{若 $v$ 在 $\nu$ 的层中或为子节点的通道点}", r"\text{if $v$ is in the layer of $\nu$ or is a child portal}")
    s = s.replace(r"\text{若 $k\in K_\nu$ 且 $v$ 为子节点的通道点}", r"\text{if $k\in K_\nu$ and $v$ is a child portal}")
    s = s.replace(r"\text{ 位于半间隙内}", r"\text{ in the half-gap}")
    s = s.replace("node[right,black] {先后次序};", "node[right,black] {age order};")
    s = s.replace("node[midway,above] {收缩};", "node[midway,above] {contract};")
    s = s.replace("node[below] {在 $h=0$ 处等同}", "node[below] {identify at $h=0$}")
    s = s.replace("node[above] {在 $H_e=4$ 处等同}", "node[above] {identify at $H_e=4$}")
    s = s.replace("at (1.05,1.10) {顶尖 $e$（$H_e$）};", "at (1.05,1.05) {顶尖 $e$ 在 $H_e$ 处};")
    s = s.replace("at (-.25,-2.45) {(b) 在一个检验袋 $B$ 处的保护};", "at (-.25,-2.65) {(b) 在一个检验袋 $B$ 处的保护};")
    s = s.replace(r"\fill (4.4,1.05) circle (2pt) node[below left=3pt and 3pt,fill=white,inner sep=1.3pt] {$c=(x_m,y_i)$};",
                  r"\fill (4.4,1.05) circle (2pt) node[below left] {$c=(x_m,y_i)$};")
    s = s.replace(r"\fill (1.0,1.05) circle (2pt) node[above=3pt,fill=white,inner sep=1.5pt] {$p_i=(x_i,y_i)$};",
                  r"\fill (1.0,1.05) circle (2pt) node[above,fill=white,inner sep=1.5pt] {$p_i=(x_i,y_i)$};")
    s = s.replace(r"\fill (0,0) circle (.035) node[below right] {$0$};", r"\fill (0,0) circle (.035) node[below left] {$0$};")
    s = s.replace(r"\makebox(0,0)[l]{\small 一个半间隙}", r"\makebox(0,0)[l]{\small one half-gap}")
    s = s.replace(r"(1.36,-.26) {$-\alpha$};", r"(.94,-.27) {$-\alpha$};")
    s = s.replace(r"(1.04,-.38) {$-\alpha>0$};", r"(.78,-.18) {$-\alpha>0$};")
    s = s.replace(r"\Lambda\text{ 是满秩格且 }", r"\Lambda\text{ is a full-rank lattice and }")
    s = s.replace(r"Y\text{ 为 Hankel 矩阵，作用于 }H", r"Y\text{ a Hankel matrix on }H")
    s = s.replace(r"M\text{ 为部分匹配}", r"M\text{ a partial matching}")
    s = s.replace(r"g\ \text{有界}", r"g\ \mathrm{bounded}")
    s = s.replace(r"\Pi^*\ \text{确定性}", r"\Pi^*\ \mathrm{deterministic}")
    s = s.replace(r"\text{ 且属于尾部情形}", r"\text{ and a tail case}")
    s = s.replace(r"\text{对每个关于原点对称的凸体 }", r"\text{for every origin-symmetric convex body }")
    maths = [m.group() for m in MATH.finditer(s)]
    if re.search(r"(?<!\\)\$|(?<!\\)\\[\[\]()]", MATH.sub("", s)):
        raise ValueError("unpaired math delimiters")
    display = [x for x in maths if x.startswith((r"\[", r"\begin", "$$"))]
    return dict(
        annotated_math=[i for i, x in enumerate(display) if NOTE.search(x)],
        inline=sorted(math_tokens(x) for x in maths if x not in display),
        display=[math_tokens(x) for x in display],
        env=ENV.findall(s), labels=LABEL.findall(s), references=sorted(REF.findall(s)),
        hyperrefs=sorted(re.findall(r"\\hyperref\[([^]]+)\]",s)),
        stacks_tags=sorted(re.findall(r"\\stacksTag\{([^}]+)\}", s)),
        citations=sorted(citations(s)), structural_commands=COMMAND.findall(s),
        companion_refs=re.findall(r"\\CompanionRef\{([^}]+)\}\{([^}]+)\}", s),
        inputs=INPUT.findall(s), bibitems=BIB.findall(s),
        nodes=[sorted(math_tokens(m.group()) for m in MATH.finditer(label))
               for _, label in NODE.findall(s)],
        tikz_geometry=[tokens(NODE.sub(r"\1{};", x)) for x in TIKZ.findall(s)],
        picture_geometry=[tokens(p) for p in PICTURE.findall(s)],
        table_rows=[table_signature(x) for x in re.findall(
            r"\\begin\{tabular\}(.*?)\\end\{tabular\}", s, re.S)],
        footnotes=re.findall(r"\\footnote\b", s),
    )


# A title may begin with nested math or span multiple lines.
def paragraphs(src):
    """Separate adjacent bibliography items even in a single source paragraph."""
    blocks = []
    for block in re.split(r"\n\s*\n", src.strip()):
        # Keep the opening commands with the first entry as in the source.
        cuts = [m.start() for m in BIB.finditer(block)][1:]
        bounds = [0, *cuts, len(block)]
        blocks.extend(block[a:b].strip("\n") for a, b in zip(bounds, bounds[1:]))
    return blocks


def math_only_tree(label):
    tail = MATH.sub("", label)
    return ("child" in tail and re.fullmatch(
        r"\s*\}(?:\s*(?:child\s*\{node(?:\[last\])?\s*\{\}|\}))*\s*", tail) is not None)


def tikz_prose(src):
    """Remove drawing keys that look like prose, retaining text and coordinates."""
    src = re.sub(r"(\\node\[(?:[^]\n]*,)?)inner sep=(?=[\d.]+pt[,\]])", r"\1inner-sep=", src)
    src = re.sub(r"(\\node\[(?:conditioned|operator)) cell\]", r"\1-cell]", src)
    src = re.sub(r"(\\draw\[)graph edge(?=[,\]])", r"\1graph-edge", src)
    src = re.sub(r"(\\draw\[[^]\n]*)\brounded corners(?=[=,\]])", r"\1rounded-corners", src)
    src = re.sub(r"(\([\w-]+\.(?:north|south)) (east|west)\)", r"\1\2)", src)
    src = re.sub(r"\\begin\{tikzpicture\}\[(?:[^\[\]]|\[[^\[\]]*\])*\]", "", src)
    src = re.sub(r"((?:\\draw|\\path|node)\[[^]\n]*)\bdensely (dashed|dotted)\b", r"\1densely-\2", src)
    src = re.sub(r"(\\path\[[^]\n]*)\bline width=", r"\1width=", src)
    src = re.sub(r"(\\draw\[[^]\n]*)\bline cap=", r"\1cap=", src)
    src = re.sub(r"(\bnode\[(?:above|below)) (left|right)=", r"\1\2=", src)
    src = re.sub(r"(\\draw\[[^\]\n]*)\bline width=", r"\1width=", src)
    src = re.sub(r"(\barc\[)\s*start angle=([^]\n]*?)end angle=", r"\1start=\2end=", src)
    src = re.sub(r"(\bnode\[(?:(?:vertex|connector),label=)?(?:above|below)) (left|right)(?=[:\]])", r"\1\2", src)
    return re.sub(r"(\\node\[[^\]\n]*anchor=)(north|south) (east|west)\b", r"\1\2\3", src)


def manuscript_title(src):
    match = re.search(r"^\\title(?:\[[^]]*\])?\{", src, re.M)
    if not match:
        return ""
    depth = 1
    for token in re.finditer(r"\\.|[{}]", src[match.end():]):
        if token[0] == "{":
            depth += 1
        elif token[0] == "}":
            depth -= 1
            if not depth:
                return src[match.end():match.end() + token.start()]
    return ""


def preamble(s):
    # 0199: translate only the prose in the references inside six macros.
    for kind, zh in (("Theorem", "定理"), ("Corollary", "推论")):
        for number in ("1.2", "4.1", "4.4"):
            citation = r"\cite{RuledApproximation2026}"
            s = s.replace("文献" + citation + "的" + zh + "~" + number,
                          kind + "~" + number + " of~" + citation)
    # Authors may share a line with the date. Split consecutive declarations
    # before checking the date and translated theorem headings separately.
    s = re.sub(r"(?<=\})(?=\\(?:date|newtheorem|newcommand|DeclareMathOperator)\b)", "\n", s)
    decl = re.findall(r"^\\(?:newcommand|DeclareMathOperator|numberwithin|theoremstyle|author|renewcommand\{\\thesection\}).*$", s, re.M)
    decl = [x for x in decl if not x.startswith(r"\newcommand{\DoNotLoadEpstopdf}")]
    theorem = re.sub(r"(\\newtheorem\{[^}]*\}(?:\[[^]]*\])?)\{[^}]*\}", r"\1{}", s)
    return [tokens(v) for v in decl + re.findall(r"^\\newtheorem.*$", theorem, re.M)]


def report_inputs(original, en):
    """0240. Project the exact two-PDF driver onto the editable input layout.

    The summary is dated and the report repeats the same title without a
    date. Check the known Pandoc header before lifting only the printed
    metadata to the shared preamble. Compare both document bodies in full.
    """
    if (en != {"main.tex", "summary.tex", "part-1.tex"} or
            read(original / "main.tex")[1] != "1f56e97e7001f0e939a85975b51de0e8c8487b492ac5657daea1121ca096da37"):
        raise ValueError("Unexpected two-PDF driver")
    parts = {}
    for name in ("summary.tex", "part-1.tex"):
        header, body = read(original / name)[0].split(MARKER)
        text, tail = body.split(r"\end{document}")
        if tail.strip():
            raise ValueError("Unexpected text after document")
        parts[name] = text.strip()
        if name == "summary.tex":
            if hashlib.sha256(header.encode()).hexdigest() != (
                    "e57e006b3ec1875c0a2c4b4ce6232218505e00d1365f51274be3f487f1901a86"):
                raise ValueError("Unexpected summary preamble")
            title = manuscript_title(header)
        elif (manuscript_title(header) != title or header.count(r"\author{OpenAI}") != 1
              or header.count(r"\date{}") != 1):
            raise ValueError("Report metadata mismatch")
    parts["main.tex"] = header.replace(r"\date{}", r"\date{October 5, 2026}") + MARKER + (
        "\n\\label{s-summary}\\input{summary}\n\\label{s-part-1}\\input{part-1}\n\\end{document}")
    return parts


def permanence_words(s):
    """0283. Match the literal case conditions and each external locator."""
    for en, zh in (
        (r"\text{and thus}", r"\text{从而}"),
        (r"\text{if }", r"\text{若 }"),
        (r"\text{whenever }", r"\text{只要 }"),
        (r"\text{for every slope $r$ of type $k-1$.}", r"\text{对每个斜率 $r$ 都成立，只要其类型为 $k-1$。}"),
        (r"\cite[Corollary~4.11]", r"\cite[推论~4.11]"),
        (r"\cite[Definition~4.1]", r"\cite[定义~4.1]"),
        (r"\cite[Lemma~2.1 and Corollary~2.2]", r"\cite[引理~2.1 和推论~2.2]"),
        (r"\cite[Remark~6.1.E]", r"\cite[注~6.1.E]"),
        (r"\cite[Section~3]", r"\cite[第~3 节]"),
        (r"\cite[Section~8, final remark]", r"\cite[第~8 节末注]"),
        (r"\cite[Theorems~1.1 and~1.3]", r"\cite[定理~1.1 和~1.3]"),
        (r"\cite[Theorem~4.2]", r"\cite[定理~4.2]"),
        (r"\cite[Theorem~5.1]", r"\cite[定理~5.1]"),
        (r"\cite[Theorem~6.4]", r"\cite[定理~6.4]"),
    ):
        s = s.replace(en, zh)
    return s


def crossing_words(s):
    """0306. Qualifiers, the local ordering, the two diagrams and the two-page drawing."""
    for src, tr in (
            (r"\text{ precedes }", r"\text{ 先于 }"),
            (r"\text{ points out of }w", r"\text{ 从 }w\text{ 出发}"),
            (r"\text{ points into }", r"\text{ 指向 }"),
            (r"w\text{ an endpoint}\\\text{of both }e,f", r"w\text{ 为 }e,f\\\text{的公共端点}"),
            (r"\text{ incident with }", r"\text{ 关联于 }"),
            (r"\text{if }", r"\text{若 }"),
            (r"\text{for every }", r"\text{对每个 }"),
            (r"\text{otherwise}", r"\text{其余情形}"),
            (r"\text{as a polynomial in }u,v", r"\text{视为关于 }u,v\text{ 的多项式}"),
            # Keep C and E clear of the disk boundary; the chords do not move.
            (r"\node[below right] at (.57,0) {$C$}", r"\node[below right] at (.88,0) {$C$}"),
            (r"\node[above right] at (0,.62) {$E$}", r"\node[above right] at (0,.85) {$E$}"),
            (r"{right shift}", r"{右移}"),
            (r"{left shift}", r"{左移}"),
            (r"{same spoke}", r"{同一辐条}"),
            (r"{average: $", r"{平均值为 $"),
            (r"{factor out\\", r"{提出因子\\"),
            (r"{delete nodes\\", r"{删去节点\\"),
            (r"{First page: $", r"{第一页取 $"),
            (r"{Second page: $", r"{第二页取 $"),
            (r"$ crossings}", r"$ 个交叉点}"),
            (r"\cite[Appendix~A]", r"\cite[附录~A]"),
            (r"\cite[Lemma~3.1]", r"\cite[引理~3.1]"),
            (r"\cite[Sections~2--3]", r"\cite[第~2--3 节]"),
            (r"\cite[Section~3]", r"\cite[第~3 节]"),
            (r"\cite[Section~4]", r"\cite[第~4 节]"),
            (r"\cite[Section~5.1]", r"\cite[第~5.1 节]"),
            (r"\cite[Theorems~1--3]", r"\cite[定理~1--3]"),
            (r"\cite[Theorem~1]", r"\cite[定理~1]"),
            (r"\cite[Theorem~4]", r"\cite[定理~4]")):
        s = s.replace(src, tr)
    return s


def crossing_paper(name, src, tr):
    """Keep full formula, theorem, reference and diagram sequences within each block."""
    from limit_cycles import events
    a, b = crossing_words(src), tr
    if name == "main.tex":
        def body(s):
            start = s.index(r"\begin{abstract}")
            front = s[start:s.index(r"\end{abstract}", start)]
            end = s.rindex(r"\end{proof}") + len(r"\end{proof}")
            return front + "\n\n" + s[s.index(r"\section{", start):end]
        a, b = body(a), body(b)
    if [tokens(x) for x in TIKZ.findall(a)] != [tokens(x) for x in TIKZ.findall(b)]:
        raise ValueError("crossing diagram differs")
    left, right = paragraphs(a), paragraphs(b)
    if [events(x) for x in left] != [events(x) for x in right]:
        raise ValueError("crossing paragraph events differ")
    for mark in (r"\emph{", r"\caption{", r"\appendix", r"\footnote{"):
        if [x.count(mark) for x in left] != [x.count(mark) for x in right]:
            raise ValueError("crossing prose structure differs")
    # The English driver declares its title, author and date after the document
    # starts. Match all three with the ctexart preamble using the usual checks.
    if name == "main.tex":
        head = ("\\title{The crossing number of complete graphs}\n"
                "\\author{OpenAI}\n\\date{September 23, 2026}\n")
        if src.count(MARKER + "\n" + head) != 1:
            raise ValueError("crossing title block differs")
        src = src.replace(MARKER + "\n" + head, head + MARKER + "\n")
    return crossing_words(src)


def bipartite_words(s):
    """0307. Bind the inequalities, spoke signs, caption text and locators."""
    for src, tr in (
            (r"\text{ precedes }", r"\text{ 先于 }"),
            (r"\text{ is oriented out of }v", r"\text{ 定向为从 }v\text{ 出发}"),
            (r"\text{ is oriented into }v", r"\text{ 定向为指向 }v"),
            (r"v\text{ an endpoint}\\\text{of both }e,f", r"v\text{ 为 }e,f\\\text{的公共端点}"),
            (r"\text{ incident with }", r"\text{ 关联于 }"),
            (r"\text{if }", r"\text{若 }"),
            (r"\text{or if }", r"\text{或若 }"),
            (r"\text{for every }", r"\text{对每个 }"),
            (r"\text{ for every }", r"\text{ 对每个 }"),
            (r"\text{ for some }", r"\text{ 对某些 }"),
            (r"\text{divides }", r"\text{整除 }"),
            # 留出弦端点负号下方的间距。两段说明一同下移，弦和辐条的坐标不变。
            (r"at (0,-1.92)", r"at (0,-2.34)"),
            (r"at (1,-1.92)", r"at (1,-2.34)"),
            (r"{left shift}", r"{左移}"),
            (r"{right shift}", r"{右移}"),
            (r"{Transverse chords:\\signed intersection $+1$.}", r"{两弦横截相交\\带符号交数为 $+1$。}"),
            (r"{A shared outgoing spoke:\\the two order signs average to $0$.}",
             r"{共用一条向外的辐条\\两个次序符号的平均值为 $0$。}"),
            (r"{$q<p\le4$:\\first remove row $p=4$,\\then column $q=1$.}",
             r"{若 $q<p\le4$，先删去行 $p=4$，\\再删去列 $q=1$。}"),
            (r"{Remaining triangles:\\swap the two coordinate roles\\and exchange the surviving groups.}",
             r"{对余下的三角形，互换两个坐标的角色，\\再交换保留下来的两组节点。}"),
            (r"\cite[Sections~2--3]", r"\cite[第~2--3 节]"),
            (r"\cite[Section~3, equations~(6)--(7)]", r"\cite[第~3 节，式~(6)--(7)]"),
            (r"\cite[Section~3, equation~(3.2)]", r"\cite[第~3 节，式~(3.2)]"),
            (r"\cite[Section~8, equation~(17)]", r"\cite[第~8 节，式~(17)]"),
            (r"\cite[Theorem~1 and Corollary~1.1]", r"\cite[定理~1 和推论~1.1]"),
            (r"\cite[p.~658]", r"\cite[第~658 页]"),
            (r"\cite[pp.~8--9]", r"\cite[第~8--9 页]")):
        s = s.replace(src, tr)
    return re.sub(
        r"w\\text\{ on the open counterclockwise arc\}\\\\\s*\\text\{from the start to the end of \}C",
        lambda _: r"w\text{ 在从 }C\text{ 的起点到终点的}\\\text{逆时针边界开弧上}", s)


def bipartite_paper(name, src, tr):
    """Compare paragraph events including source qualifiers and the complete TikZ code."""
    from limit_cycles import events
    a, b = bipartite_words(src), tr
    if name == "paper.tex":
        def body(s):
            front = s[s.index(r"\begin{abstract}"):s.index(r"\end{abstract}")]
            return front + "\n\n" + s[s.index(r"\input{sections/introduction}"):
                                      s.index(r"\input{sections/normalization}") + len(r"\input{sections/normalization}")]
        a, b = body(a), body(b)
    if [tokens(x) for x in TIKZ.findall(a)] != [tokens(x) for x in TIKZ.findall(b)]:
        raise ValueError("bipartite diagram differs")
    left, right = paragraphs(a), paragraphs(b)
    if [events(x) for x in left] != [events(x) for x in right]:
        raise ValueError("bipartite paragraph events differ")
    for mark in (r"\emph{", r"\caption{", r"\appendix", r"\footnote{", r"\item", r"\qed", r"\textup{"):
        if [x.count(mark) for x in left] != [x.count(mark) for x in right]:
            raise ValueError("bipartite prose structure differs")
    return bipartite_words(src)


def hindman_words(s):
    """0305. Translate the prose in the proof map, formulas and locators."""
    for src, tr in (
            (r"Arithmetic scales and divisor weights\\", r"算术尺度与约数权重\\"),
            (r"Rough progressions and cube lifts\\", r"公差为粗数的等差数列与立方体提升\\"),
            (r"Weighted counts and bounded models\\", r"加权计数与有界模型\\"),
            (r"Finite polynomial recurrence\\", r"有限多项式回返\\"),
            (r"Product-chain selection and a positive weighted count\\", r"乘积链的选取与正的加权计数\\"),
            (r"Section~\ref{sec:arithmetic}};", r"第~\ref{sec:arithmetic} 节};"),
            (r"Sections~\ref{sec:rough-progressions}--\ref{sec:cube-limits}};",
             r"第~\ref{sec:rough-progressions}--\ref{sec:cube-limits} 节};"),
            (r"Prediction, Sections~\ref{sec:correlation}--\ref{sec:prediction}};",
             r"预测，第~\ref{sec:correlation}--\ref{sec:prediction} 节};"),
            (r"Alignment, Section~\ref{sec:alignment}};", r"对齐，第~\ref{sec:alignment} 节};"),
            (r"Theorem~\ref{thm:main} and Corollary~\ref{cor:distinct-expressions}};",
             r"定理~\ref{thm:main} 和推论~\ref{cor:distinct-expressions}};"),
            (r"\text{for every }", r"\text{对每个 }"),
            (r"\text{on }", r"\text{在区间 }"),
            (r"\text{for all }", r"\text{对所有 }"),
            (r"\text{ and all blocks }", r"\text{ 及所有块 }"),
            (r"\text{for every fixed }", r"\text{对每个固定的 }"),
            (r"\text{ for some }", r"\text{ 对某些 }"),
            (r"\text{ for every }", r"\text{ 对每个 }"),
            (r"\text{ fails}", r"\text{ 不成立}"),
            (r"\text{ holds}", r"\text{ 成立}"),
            (r"\text{ invariant}", r"\text{ 不变}"),
            (r"\hbox{and}", r"\hbox{和}"),
            (r"\text{periodized cube at }", r"\text{周期化立方体的值，参数为 }"),
            (r"\text{ is }", r"\text{ 是 }"),
            (r"\text{-smooth}", r"\text{-光滑的}"),
            (r"\text{Haar image on }", r"\text{下列空间上的 Haar 像测度 }"),
            (r"\hbox{is}", r"\hbox{为}"),
            (r"\text{ for all }", r"\text{ 对所有 }"),
            (r"\text{holds for some prescribed slot }", r"\text{成立于某个指定位置 }"),
            (r"\text{or}", r"\text{或}"),
            (r"\text{center}", r"\text{中心值}"),
            (r"\text{translated value}", r"\text{平移后的值}")):
        s = s.replace(src, tr)
    locators = (
        ("Conjecture~1.2 and Theorem~1.3", "猜想~1.2 和定理~1.3"),
        ("Corollary~3.7", "推论~3.7"),
        ("Definitions~A.5--A.6 and Lemma~2.9", "定义~A.5--A.6 和引理~2.9"),
        ("Definition~3.1 and Section~5", "定义~3.1 和第~5 节"),
        ("Equation~(1.1)", "式~(1.1)"),
        ("Proposition~11.5, proof of Proposition~11.2, and Appendix~E", "命题~11.5、命题~11.2 的证明和附录~E"),
        ("Proposition~2.4", "命题~2.4"),
        ("Question~17.18", "问题~17.18"),
        ("Section~2 and Appendix~A", "第~2 节和附录~A"),
        ("Section~5, Steps~II--IV", "第~5 节，步骤~II--IV"),
        ("Theorems~1.5 and 1.7", "定理~1.5 和~1.7"),
        ("Theorem~1.4 and Corollary~1.5", "定理~1.4 和推论~1.5"),
        ("Theorem~2 and Corollary~1.1", "定理~2 和推论~1.1"),
        ("p.~3 and Section~3, arXiv:1311.6170v3", "第~3 页及第~3 节，arXiv:1311.6170v3"),
        ("p.~82", "第~82 页"),
        ("proof of Proposition~4.1", "命题~4.1 的证明"),
        *((f"Section~{i}",f"第~{i} 节") for i in (2,4,5)),
        *((f"Theorem~{v}",f"定理~{v}") for v in ("1.1","1.19","1.2","1.23","1.3","2.5","2.9","8.6")),
    )
    names = dict(locators)
    def locator(m):
        key = " ".join(m[1].split())
        return r"\cite[" + names.get(key, m[1]) + "]"
    return re.sub(r"\\cite\[([^]]+)\]", locator, s)


def hindman_paper(name, src, tr):
    """Compare each paragraph, the full diagram and all translated qualifiers."""
    from limit_cycles import events
    a = hindman_words(src)
    if name == "references.tex":
        for x, y in zip(paragraphs(a), paragraphs(tr)):
            if not BIB.search(x):
                continue
            title = TITLE.findall(y)
            if len(title) != 1 or features(x)["inline"] != features(title[0])["inline"]:
                raise ValueError("Hindman bibliography title math differs")
        return a
    b = tr
    if name == "main.tex":
        def body(s):
            abstract = s[s.index(r"\begin{abstract}"):s.index(r"\end{abstract}")]
            return abstract + "\n\n" + "\n".join(INPUT.findall(s[s.index(r"\end{abstract}"):]))
        if INPUT.findall(a[a.index(r"\end{abstract}"):]) != INPUT.findall(b[b.index(r"\end{abstract}"):]):
            raise ValueError("Hindman section order differs")
        a, b = body(a), body(b)
    if [tokens(x) for x in TIKZ.findall(a)] != [tokens(x) for x in TIKZ.findall(b)]:
        raise ValueError("Hindman proof map differs")
    left, right = paragraphs(a), paragraphs(b)
    if [events(x) for x in left] != [events(x) for x in right]:
        raise ValueError("Hindman paragraph events differ")
    for mark in (r"\item", r"\emph{", r"\paragraph{", r"\caption{", r"\footnote{", r"\noindent"):
        if [x.count(mark) for x in left] != [x.count(mark) for x in right]:
            raise ValueError("Hindman text structure differs")
    return hindman_words(src)


def cover_words(s):
    """0304. Translate only the stated diagram, equation and locator strings."""
    for src,tr in (
            (r"Ambient coordinates", r"环境平面坐标"),
            (r"Small-plane coordinates", r"小平面坐标"),
            (r"Ordinary vertex in $V_d$", r"$V_d$ 中的普通顶点"),
            (r"Special vertex in $V_d$", r"$V_d$ 中的特殊顶点"),
            (r"{embed}", r"{嵌入}"),
            (r"{apply $f$}", r"{应用 $f$}"),
            (r"\text{so that }", r"\text{因而 }"),
            (r"\text{on each side}", r"\text{在每一侧均成立}"),
            (r"\text{for every projective line }", r"\text{对每条射影直线 }"),
            (r"\text{witnesses }", r"\text{个见证 }"),
            (r"\text{for every affine line }", r"\text{对每条仿射直线 }"),
            (r"\text{for every }", r"\text{对每个 }"),
            (r"\text{ which is not one of the tuple lines}", r"\text{ 且不属于该元组中的直线}"),
            (r"\text{for every admissible tuple}", r"\text{对每个容许元组}"),
            (r"\text{past}", r"\text{过去的信息}"),
            (r"\text{ in the chunk}", r"\text{ 在该批中}"),
            (r"\text{for regular }", r"\text{对正则的 }"),
            (r"\text{for every proper subfield }", r"\text{对每个真子域 }"),
            (r"\cite[Conjecture~1]", r"\cite[猜想~1]"),
            (r"\cite[Conjecture~2.8]", r"\cite[猜想~2.8]"),
            (r"\cite[Conjecture~6]", r"\cite[猜想~6]"),
            (r"\cite[Lemma 3.2 and Proposition 3.3]", r"\cite[引理~3.2 和命题~3.3]"),
            (r"\cite[Lemmas~A.2--A.3]", r"\cite[引理~A.2--A.3]"),
            (r"\cite[Lemma~A.1]", r"\cite[引理~A.1]"),
            (r"\cite[Lemma~A.2]", r"\cite[引理~A.2]"),
            (r"\cite[Lemma~A.3]", r"\cite[引理~A.3]"),
            (r"\cite[Proposition 2.1 and Section 3]", r"\cite[命题~2.1 和第~3 节]"),
            (r"\cite[Section 1.1, Proposition 1.5]", r"\cite[第~1.1 节，命题~1.5]"),
            (r"\cite[Section 4, Lemma 11 and Proposition 12]", r"\cite[第~4 节，引理~11 和命题~12]"),
            (r"\cite[Section 5, Lemmas 5.1--5.2]", r"\cite[第~5 节，引理~5.1--5.2]"),
            (r"\cite[Section 6]", r"\cite[第~6 节]"),
            (r"\cite[Sections 3--4 and 6]", r"\cite[第~3--4 节和第~6 节]"),
            (r"\cite[Section~3]", r"\cite[第~3 节]"),
            (r"\cite[Theorem (1.6) and Proposition (2.1)]", r"\cite[定理 (1.6) 和命题 (2.1)]"),
            (r"\cite[p.~324]", r"\cite[第~324 页]")):
        s = s.replace(src,tr)
    return s


def cover_paper(name, src, tr):
    """0304. Check the two coordinate systems, markers and the footnote."""
    a = cover_words(src)
    if name == "paper.tex":
        def body(s):
            start = s.index(r"\begin{abstract}")
            end = s.index(r"\end{abstract}", start)
            stop = s.index(r"\input{construction}", end)
            return s[start:end] + "\n\n" + s[s.index(r"\section{",end):stop] + r"\input{construction}"
        first,second = body(a),body(tr)
        expected = [r"White 在其预印本的“方法”一节中提到，GPT-5.6 Sol 和 Claude 提供了帮助。"]
        if re.findall(r"\\footnote\{([^{}]*)\}",second) != expected:
            raise ValueError("White footnote differs")
        ryser_paper("introduction.tex",first,second)
    else:
        ryser_paper(name,a,tr)
    return a


def ryser_words(s):
    """0303. Translate only the stated diagram, equation and locator strings."""
    for src,tr in (
            ("original class:", "原平行类："), (r"$q-4$ other lines", r"其余 $q-4$ 条直线"),
            ("new blocks:", "新块："), ("$q-4$ blocks", "$q-4$ 个块"),
            ("$1$ merged block", "$1$ 个合并块"), ("$4$ pair blocks", "$4$ 个二元块"),
            (r"\text{for every }", r"\text{对每个 }"),
            (r"\text{$D$-visible profiles}", r"\text{$D$ 型可见分布}"),
            (r"\text{$C$-visible profiles}", r"\text{$C$ 型可见分布}"),
            (r"\text{some }C\text{ has }",r"\text{存在 }C\text{ 使 }"),
            (r"\hbox{ survives before removal and its slot is }",r"\hbox{ 在移除前存活且其所在的槽位为 }"),
            (r"\text{ using }",r"\text{ 用到 }"),
            (r"\hbox{no bad event}",r"\hbox{无坏事件发生}"),
            (r"\hbox{ all prescriptions}",r"\hbox{ 全部指定条件成立}"),
            (r"\text{otherwise}",r"\text{其他情形}"),
            (r"\hbox{ prescribed choices in }s\hbox{ slots}",r"\hbox{ 在 }s\hbox{ 个槽位中作出指定选择}"),
            (r"\text{ and these choices}",r"\text{ 且作出这些选择}"),
            (r"\text{ and the local condition fails at some }",r"\text{ 且局部条件在某个点处不成立，该点为 }"),
            (r"\text{extension bound}",r"\text{扩展界}"), (r"\text{alignment}",r"\text{对齐}")):
        s = s.replace(src,tr)

    def locator(m):
        t = re.sub(r"Section~([0-9.]+)",r"第~\1 节",m[1])
        t = t.replace(r"after Theorem~2",r"定理~2 之后")
        t = t.replace(r"proof of Theorem~10, part~II",r"定理~10 的证明第~II 部分")
        for x,y in (("Result","结果"), ("Conjecture","猜想"), ("Theorem","定理"),
                    ("Lemma","引理"), ("Corollary","推论"), (", ", "，")):
            t = t.replace(x,y)
        return r"\cite[" + t + "]"
    return re.sub(r"\\cite\[([^]]+)\]", locator, s)


def ryser_paper(name, src, tr):
    """Compare the two pictures and the order of all events within paragraphs."""
    from limit_cycles import events
    a = source = ryser_words(src)
    b = tr
    if name == "paper.tex":
        def body(s):
            start = s.index(r"\begin{abstract}")
            end = s.index(r"\end{abstract}", start)
            stop = s.index(r"\input{elementary}", end)
            return s[start:end] + "\n\n" + s[s.index(r"\section{",end):stop] + r"\input{elementary}"
        a,b = body(a),body(b)
    if [tokens(x) for x in TIKZ.findall(a)] != [tokens(x) for x in TIKZ.findall(b)]:
        raise ValueError("Ryser diagram differs")
    first, second = paragraphs(a), paragraphs(b)
    if [events(t) for t in first] != [events(t) for t in second]:
        raise ValueError("Ryser formula, reference or order differs")
    for mark in (r"\item",r"\emph{",r"\caption{",r"\input{",r"\paragraph{",r"\footnote{",
                 r"\textup{", r"\appendix"):
        if [t.count(mark) for t in first] != [t.count(mark) for t in second]:
            raise ValueError("Ryser prose structure differs")
    return source


def sid_words(s):
    """0302. Bind translated qualifiers, captions within figures and table cells."""
    # Separate the two outer set labels from the ellipse strokes.
    for src,tr in (
            (r"\node[blue!60!black] at (-2.4,1.35) {$U_e$};",
             r"\node[blue!60!black] at (-2.4,1.62) {$U_e$};"),
            (r"\node[orange!70!black] at (2.4,1.35) {$U_f$};",
             r"\node[orange!70!black] at (2.4,1.62) {$U_f$};"),
            ("bit positions at which the two faces on $e$\n differ", "边 $e$ 上两个面取值不同的比特位"),
            ("for every $a,b$ and every nonempty $\\alpha$.", "对每个 $a,b$ 和每个非空的 $\\alpha$。"),
            ("if $\\alpha\\cap\\beta=\\varnothing$ and\n $\\alpha\\cup\\beta\\ne\\varnothing$.",
             "若 $\\alpha\\cap\\beta=\\varnothing$ 且 $\\alpha\\cup\\beta\\ne\\varnothing$。"),
            (r"\text{ is nonsingular}",r"\text{ 非奇异}"),
            (r"\text{ and }",r"\text{ 和 }"),
            (r"\text{ are nonsingular}",r"\text{ 均非奇异}"),
            (r"\text{ nonsingular}",r"\text{ 非奇异}"),
            (r"\text{ nonsingular of sign }",r"\text{ 非奇异且符号为 }"),
            (r"\text{ is nonsingular for every }\ell",r"\text{ 非奇异，对每个 }\ell"),
            (r"\text{ nonsingular for every }e\in E",r"\text{ 非奇异，对每个 }e\in E"),
            (r"\text{ for every }",r"\text{ 对每个 }"),
            (r"\text{is a bijection from }",r"\text{是从 }"),
            (r"\text{ to }\Lag(S^\perp/S).",r"\text{ 到 }\Lag(S^\perp/S)\text{ 的双射。}"),
            (r"\text{ is isotropic}",r"\text{ 是迷向的}"),
            (r"\text{tuple}",r"\text{元组}"),
            (r"\text{actual parameter tuples}",r"\text{实际参数元组}"),
            (r"\text{the prescribed profile on }j",r"\text{在 }j\text{ 上指定的维数数据}"),
            (r"\text{ in class}",r"\text{ 在该类中}"),
            (r"\text{profile}",r"\text{维数数据}"),
            (r"\text{or}",r"\text{或}"),
            (r"\text{ even for every }",r"\text{ 为偶数，对每个 }")):
        s = s.replace(src,tr)

    for src,tr in (
            (r"Face&\multicolumn{3}{c}{Points}&\multicolumn{3}{c}{Opposite face}&Bits",
             r"面&\multicolumn{3}{c}{点}&\multicolumn{3}{c}{对面}&比特"),
            ("{Bit class}&Face order&New points after the first face","{比特类}&面的次序&首面之后新增的点"),
            ("Position&Value&&","位置&取值&&"),
            ("Choice & Upper-bound factor","选择 & 上界因子"),
            ("Common space and its three containments","公共空间及其三个包含关系"),
            ("Center intersection and normalized incidence conditions","中心交空间与归一化关联条件"),
            (r"Subspaces \(R_i\) inside the reduced center",r"约化中心内的子空间 \(R_i\)"),
            ("Nullities of the restricted difference forms","限制后的差形式的零度"),
            (r"Fixed triple system\\Section~\ref{sec:complex}",r"固定的三元系\\第~\ref{sec:complex} 节"),
            (r"Activation supports\\and type scores\\Section~\ref{sec:kernel}",
             r"激活支集\\与类型得分\\第~\ref{sec:kernel} 节"),
            (r"Transverse contribution\\Section~\ref{sec:transverse}",r"横截部分的贡献\\第~\ref{sec:transverse} 节"),
            (r"Weighted singular\\bound\\Sections~\ref{sec:orbits}--\ref{sec:tail}",
             r"奇异部分的\\加权界\\第~\ref{sec:orbits}--\ref{sec:tail} 节"),
            (r"Rank-layer limit\\Lemma~\ref{lem:rank-layer}",r"秩层极限\\引理~\ref{lem:rank-layer}"),
            (r"Negative averaged coefficient\\in one limiting oriented density",
             r"一个极限定向密度中的\\负平均系数"),
            (r"Dilution and crossed product\\symmetric kernel with a strict deficit",
             r"稀释与交叉乘积\\具有严格亏量的对称核"),
            (r"Sampling a finite simple host $G$\\Lemma~\ref{lem:finite-host}",
             r"采样得到有限简单宿主图 $G$\\引理~\ref{lem:finite-host}")):
        s = s.replace(src,tr)

    def locator(m):
        t = re.sub(r"Sections?~([0-9.-]+)",r"第~\1 节",m[1])
        for x,y in (("Theorems", "定理"), ("Theorem", "定理"), ("Lemma", "引理"),
                    ("Proposition", "命题"), ("equation","式"), ("Conjecture", "猜想"),
                    ("Exercises", "习题"), ("Exercise", "习题"), (", and ", " 以及"),
                    (" and ", " 和"), (", ", "，")):
            t = t.replace(x,y)
        return r"\cite[" + t + "]"
    return re.sub(r"\\cite\[([^]]+)\]", locator, s)


def sid_paper(name, src, tr):
    """Compare the expression order within paragraphs, both diagrams and the three tabulars."""
    from limit_cycles import events
    a = source = sid_words(src)
    b = tr
    if name == "main.tex":
        def abstract(s):
            return s[s.index(r"\begin{abstract}"):s.index(r"\end{abstract}")]
        a,b = abstract(a),abstract(b)
    for env in ("tikzpicture", "tabular"):
        pattern = re.compile(r"\\begin\{"+env+r"\}.*?\\end\{"+env+r"\}", re.S)
        if [tokens(x) for x in pattern.findall(a)] != [tokens(x) for x in pattern.findall(b)]:
            raise ValueError("Sidorenko " + env + " differs")
    first, second = paragraphs(a), paragraphs(b)
    if [x.count("sigma-field") for x in first] != [x.count(r"\ensuremath{\sigma}-代数") for x in second]:
        raise ValueError("Sidorenko conditioning differs")
    # A TikZ line break directly before a new math span occurs at the corner.
    def ordered(t):
        return events(t.replace(r"\\$", r"\\ $"))
    if [ordered(t) for t in first] != [ordered(t) for t in second]:
        raise ValueError("Sidorenko formula, reference or order differs")
    for mark in (r"\item", r"\emph{", r"\caption{", r"\input{", r"\paragraph{", r"\footnote{"):
        if [t.count(mark) for t in first] != [t.count(mark) for t in second]:
            raise ValueError("Sidorenko prose structure differs")
    return source


def pin_words(s):
    """0309. Keep qualifiers, the multiset, and each citation locator explicit."""
    for en, zh in ((" exists", " 存在"), (" in probability", "（依概率收敛）"),
                   (" on ", " 于 "), ("$Q$-almost surely", "$Q$-几乎必然"),
                   ("-almost surely", "-几乎必然")):
        s = s.replace(r"\text{" + en + "}", r"\text{" + zh + "}")
    for en, zh in (("Introduction", "引言"), ("Section~2.1", "第~2.1 节"),
                   ("Section~2, Equation~(5)", "第~2 节，式~(5)"), ("Problem~16", "问题~16"),
                   ("Conjecture~4.7", "猜想~4.7"), ("Theorems~3.1 and~4.1", "定理~3.1 和~4.1"),
                   ("Theorems~7.14--7.15 and Lemma~8.6", "定理~7.14--7.15 和引理~8.6"),
                   ("Proposition~5.3 and Theorems~4.2,~3.2", "命题~5.3 和定理~4.2、~3.2"),
                   ("Proposition~5.3 and Theorem~4.2", "命题~5.3 和定理~4.2")):
        s = s.replace(r"\cite[" + en + "]", r"\cite[" + zh + "]")
    s = s.replace(r"\cite[Theorem~", r"\cite[定理~")
    if r"\begin{tikzpicture}" in s:
        s = s.replace("Original partition, ", "原划分，").replace("Giant $G$", "巨胞 $G$")
        s = s.replace("Transformed multiset", "变换后的多重集")
    return s


def pin_paper(name, src, tr):
    """0309. Verify both tables by cell and preserve the two copies in Fig. 1."""
    from limit_cycles import events
    a = source = pin_words(src)
    b = tr
    if name == "main.tex":
        def abstract(s):
            return s[s.index(r"\begin{abstract}"):s.index(r"\end{abstract}")]
        a,b = abstract(a),abstract(b)
    if [tokens(x) for x in TIKZ.findall(a)] != [tokens(x) for x in TIKZ.findall(b)]:
        raise ValueError("pinned distance diagram differs")

    def tables(t):
        for tab in re.findall(r"\\begin\{tabular\}(.*?)\\end\{tabular\}", t, re.S):
            spec = re.search(r"\\(?:toprule|hline)\b", tab)
            if spec is None:
                raise ValueError("pinned distance table header missing")
            yield tokens(tab[:spec.start()])
            for row in tab[spec.start():].split(r"\\"):
                yield [(events(col), re.findall(r"\\(?:toprule|midrule|bottomrule|hline)\b", col))
                       for col in row.split("&")]

    if list(tables(a)) != list(tables(b)):
        raise ValueError("pinned distance table differs")
    first, second = paragraphs(a), paragraphs(b)
    if [events(t) for t in first] != [events(t) for t in second]:
        raise ValueError("pinned distance formula or reference sequence differs")
    for mark in (r"\item", r"\emph{", r"\caption{", r"\paragraph{", r"\footnote{",
                 r"\section{", r"\subsection{", r"\noindent", r"\textbf{"):
        if [t.count(mark) for t in first] != [t.count(mark) for t in second]:
            raise ValueError("pinned distance prose structure differs")
    for pat in (r"\\text\{[^{}]*\}", r"\\input\{[^{}]*\}", r"\\cite\[[^]]+\]"):
        if [re.findall(pat,t) for t in first] != [re.findall(pat,t) for t in second]:
            raise ValueError("pinned distance qualifier or input differs")
    return source


def unit_words(s):
    """0310. Pin each mathematical qualifier, locator, and bit-diagram legend."""
    words = {
        " a center state": " 为中心状态", " and ": " 和 ", " archimedean": " 为阿基米德素位",
        " exceptional": " 为例外点", " for every ": " 对每个 ", " holds": " 中恰有一式成立",
        " is": " 为", " is bad": " 为坏的", " is inconsistent": " 不相容",
        " is inconsistent at ": " 不相容于层 ", " nonarchimedean": " 为非阿基米德素位",
        " or ": " 或 ", "at a common level": "在常见层上", "at a damaged level": "在受损层上",
        "at a good rare level": "在良好稀有层上", "bad edge": "坏边", "base": "基部",
        "common contribution to ": "常见层所贡献的 ", "exactly one of ": "在 ",
        "good rare": "良好稀有层", "or": "或", "otherwise": "其他情形", "score": "得分",
        "tuples at which the test vanishes": "使检验式为零的元组", "when ": "当 ", "and": "和",
    }
    def qualifier(m):
        return m[1] + words.get(m[2], m[2]) + "}"
    s = re.sub(r"(\\(?:text|hbox)\{)([^{}]+)\}", qualifier, s)

    def locator(m):
        t = re.sub(r"Sections?~([0-9.\-]+)", r"第~\1 节", m[1])
        for en, zh in (("proof of Lemma~1", "引理~1 的证明"), ("Theorems", "定理"),
                       ("Theorem", "定理"), ("Lemmas", "引理"), ("Lemma", "引理"),
                       ("Proposition", "命题"), ("Remark", "注"), ("Conjecture", "猜想"),
                       (", ", "，"), (" and~", " 和~"), (" and ", " 和")):
            t = t.replace(en, zh)
        return r"\cite[" + t + "]"
    s = re.sub(r"\\cite\[([^]]+)\]", locator, s)
    if r"\begin{tikzpicture}" in s:
        s = s.replace("different bits", "比特不同").replace("central window $J$", "中央窗口 $J$")
    return s


def unit_paper(name, src, tr):
    """0310. Preserve source environments even where the supplied PDF says Theorem."""
    from limit_cycles import events
    a = source = unit_words(src)
    b = tr
    if name == "main.tex":
        def abstract(s):
            return s[s.index(r"\begin{abstract}"):s.index(r"\end{abstract}")]
        a, b = abstract(a), abstract(b)
    if [tokens(x) for x in TIKZ.findall(a)] != [tokens(x) for x in TIKZ.findall(b)]:
        raise ValueError("unit distance diagram differs")
    first, second = paragraphs(a), paragraphs(b)
    if [events(t) for t in first] != [events(t) for t in second]:
        raise ValueError("unit distance formula or reference sequence differs")
    for mark in (r"\item", r"\emph{", r"\caption{", r"\paragraph{", r"\footnote{",
                 r"\section{", r"\subsection{", r"\noindent", r"\textbf{"):
        if [t.count(mark) for t in first] != [t.count(mark) for t in second]:
            raise ValueError("unit distance prose structure differs")
    for pat in (r"\\(?:text|hbox)\{[^{}]*\}", r"\\input\{[^{}]*\}", r"\\cite\[[^]]+\]",
                r"\\(?:begin|end)\{(?:lemma|proposition|theorem|corollary|proof)\}",
                r"\\Cref\{[^{}]*\}"):
        if [re.findall(pat,t) for t in first] != [re.findall(pat,t) for t in second]:
            raise ValueError("unit distance predicate, environment or input differs")
    return source


def kl_words(s):
    """0311. Translate display predicates, table entries, locators and diagram text."""
    for en, zh in (
        (r"\text{ for a reflection }t'", r"\text{ 对某个反射 }t'\text{ 成立}"),
        (r"\text{ for a reflection }t", r"\text{ 对某个反射 }t\text{ 成立}"),
        (r"\text{and}", r"\text{且}"), (r"\text{is odd}", r"\text{ 为奇数}"),
        (r"\text{entrywise}", r"\text{逐分量成立}"),
        (r"\text{inside }B^e", r"\text{在 }B^e\text{ 中}"),
        (r"\text{upper endpoint of }e", r"e\text{ 的上端点}"),
    ):
        s = s.replace(en, zh)

    def locator(m):
        t = m[1]
        t = re.sub(r"Sections?~([0-9.\-]+)(?: and~([0-9.\-]+))?",
                   lambda v: "第~" + v[1] + (" 节和第~" + v[2] if v[2] else "") + " 节", t)
        for en, zh in (("Introduction", "引言"), ("Theorems", "定理"), ("Theorem", "定理"),
                       ("Corollaries", "推论"), ("Corollary", "推论"), ("Proposition", "命题"),
                       ("Conjecture", "猜想"), ("Definitions", "定义"), ("Definition", "定义"),
                       ("Lemma", "引理"), ("Remark", "注"), ("equation", "式"),
                       (", with ", "，并参见"), (", and ", "及"), (", ", "、"),
                       (" and~", " 和~"), (" and ", " 和")):
            t = t.replace(en, zh)
        return r"\cite[" + t + "]"

    s = re.sub(r"\\cite\[([^]]+)\]", locator, s)
    if r"\begin{tabular}" in s:
        s = s.replace("starting index&endpoint", "起点指标&终点")
        s = s.replace(r"label is later than that of $i\to j$", r"标号晚于 $i\to j$ 的标号")
        s = s.replace("&never", "&从不").replace("&always", "&总是")
    if r"\begin{tikzpicture}" in s:
        for en, zh in (
            (r"relative\\rank", r"相对\\秩"),
            ("Upper terminal kernels are free", "上方各点的末段核均自由"),
            ("at every $y>u$, in both systems.", "两个系统中每个 $y>u$ 处均成立。"),
            ("Upper polynomials agree", "上方各点的多项式相等"),
            (r"$P_{y,b}=P'_{\iota(y),b'}$ for every $y>u$.",
             r"每个 $y>u$ 均满足 $P_{y,b}=P'_{\iota(y),b'}$。"),
            ("Hilbert comparison", "希尔伯特级数的比较"),
            (r"The inclusion $I\subseteq f_eJ$ bounds each increase in Hilbert series.",
             r"由 $I\subseteq f_eJ$ 得到希尔伯特级数每次增量的上界。"),
            ("Reciprocity and cancellation", "互反性与消去"),
            ("Cancel the upper terms; compare in both directions.", "消去上方各项，作双向比较。"),
            ("Polynomial equality at the bottom", "底点处的多项式相等"),
            ("The strict degree bound gives $P_{u,b}=P'_{u',b'}$.",
             "由严格的次数界得 $P_{u,b}=P'_{u',b'}$。"),
            ("Equality of all edge images", "每条边的像均满足等式"),
            ("Exact endpoint comparison forces every bound to be attained: $I=f_eJ$.",
             "端点处的精确比较迫使每个界都取到，即 $I=f_eJ$。"),
            ("Bottom terminal kernels are free", "底点处的末段核均自由"),
            (r"Reverse the bottom schedule, starting from $L_u(\emptyset)=B^u$.",
             r"从 $L_u(\emptyset)=B^u$ 出发，按底点处边序的逆序进行。"),
        ):
            s = s.replace(en, zh)
    return s


def kl_paper(name, src, tr):
    """0311. Check the displayed comparisons and the two diagrams in reading order."""
    from limit_cycles import events
    a = source = kl_words(src)
    b = tr
    if name == "paper.tex":
        def abstract(s):
            return s[s.index(r"\begin{abstract}"):s.index(r"\end{abstract}")]
        a, b = abstract(a), abstract(b)
    for pat in (TIKZ, re.compile(r"\\begin\{tabular\}.*?\\end\{tabular\}", re.S)):
        if [tokens(v) for v in pat.findall(a)] != [tokens(v) for v in pat.findall(b)]:
            raise ValueError("Bruhat diagram or dihedral table differs")
    first, second = paragraphs(a), paragraphs(b)
    if [events(t) for t in first] != [events(t) for t in second]:
        raise ValueError("Bruhat formula or reference sequence differs")
    for mark in (r"\item", r"\emph{", r"\caption{", r"\section{", r"\subsection{",
                 r"\noindent", r"\textbf{", r"\footnote{"):
        if [t.count(mark) for t in first] != [t.count(mark) for t in second]:
            raise ValueError("Bruhat prose structure differs")
    for pat in (r"\\text\{[^{}]*\}", r"\\input\{[^{}]*\}", r"\\cite\[[^]]+\]",
                r"\\(?:begin|end)\{(?:lemma|proposition|theorem|corollary|proof|quote)\}"):
        if [re.findall(pat, t) for t in first] != [re.findall(pat, t) for t in second]:
            raise ValueError("Bruhat predicate, environment or input differs")
    return source


def chromatic_words(s):
    """0312. Keep the original symbols in predicates, diagram nodes and citations."""
    for en, zh in (
        (r"\text{ proper}", r"\text{ 为正常着色}"),
        (r"\text{ for all }i", r"\text{ 对每个 }i\text{ 成立}"),
        (r"\text{ and }", r"\text{ 且 }"),
        (r"\text{ independent}", r"\text{ 为独立集}"),
        (r"\text{whenever }", r"\text{只要 }"),
        (r"\text{pack shuffles}", r"\text{各组内的洗牌}"),
        (r"\text{every term of }R_P^zf\text{ has internal degree }",
         r"R_P^zf\text{ 的每一项的内部次数}"),
        (r"\text{ for every }P", r"\text{ 对每个 }P\text{ 成立}"),
        (r"\text{in }(B_a\otimes B_b)((Z^{-1}))", r"\text{在 }(B_a\otimes B_b)((Z^{-1}))\text{ 中}"),
        (r"\text{otherwise}", r"\text{其他情形}"),
        (r"\hbox{or}", r"\hbox{或}"),
        (r"\text{in the support bound}", r"\text{在支撑界内}"),
        (r"\text{for an original bridge on level }i", r"\text{对第 }i\text{ 层的原桥点}"),
        (r"\text{product states of exponent $y$ in $II$}", r"\text{$II$ 中指数为 $y$ 的乘积状态}"),
        (r"\text{product states of exponent $z$ in $I$, together with}",
         r"\text{$I$ 中指数为 $z$ 的乘积状态，连同}"),
        (r"\text{a decorated jump of $W$ from $z$ to $y$}",
         r"\text{$W$ 从 $z$ 到 $y$ 的一次带装饰跳跃}"),
        (r"\text{packet type}", r"\text{包的类型}"),
        (r"\text{retained chamber}", r"\text{保留状态所在的腔室}"),
        (r"\text{(side $II$)}", r"\text{（$II$ 侧）}"),
        (r"\text{(side $I$)}", r"\text{（$I$ 侧）}"),
        (r"\text{positive}", r"\text{正}"), (r"\text{negative}", r"\text{负}"),
    ):
        s = s.replace(en, zh)

    def locator(m):
        t = re.sub(r"Sections?~([0-9.\-]+)", r"第~\1 节", m[1])
        for en, zh in (("Appendix", "附录"), ("Theorem", "定理"), ("Lemma", "引理"),
                       ("Propositions", "命题"), ("Proposition", "命题"), ("Remark", "注"),
                       ("Corollary", "推论"), ("Conjecture", "猜想"), ("Definition", "定义"),
                       ("Equation", "式"), ("proof of 命题~10", "命题~10 的证明"),
                       (", ", "、"), (" and ", " 和 ")):
            t = t.replace(en, zh)
        return r"\cite[" + t + "]"

    s = re.sub(r"\\cite\[([^]]+)\]", locator, s)
    if r"\begin{tikzpicture}" in s:
        for en, zh in (
            ("level $1$", "第 $1$ 层"), ("level $2$", "第 $2$ 层"),
            (r"$K_i\supsetneq J$ at every interior pair; endpoints have exact mask $J$.",
             r"每个内部配对都满足 $K_i\supsetneq J$，端点的精确掩码为 $J$。"),
            (r"Solid: required-mask matching.\quad Dashed: larger exact-mask matching.",
             r"实线表示必含掩码的匹配，虚线表示较大精确掩码的匹配。"),
        ):
            s = s.replace(en, zh)
    return s


def chromatic_paper(name, src, tr):
    """0312. Check predicates, citation locators and graph diagrams in reading order."""
    from limit_cycles import events
    a = source = chromatic_words(src)
    b = tr
    if name == "paper.tex":
        def abstract(s):
            return s[s.index(r"\begin{abstract}"):s.index(r"\end{abstract}")]
        a, b = abstract(a), abstract(b)
    for pat in (TIKZ, re.compile(r"\\begin\{tabular\}.*?\\end\{tabular\}", re.S)):
        if [tokens(v) for v in pat.findall(a)] != [tokens(v) for v in pat.findall(b)]:
            raise ValueError("Chromatic diagram or table differs")
    first, second = paragraphs(a), paragraphs(b)
    if [events(t) for t in first] != [events(t) for t in second]:
        raise ValueError("Chromatic formula or reference sequence differs")
    for mark in (r"\item", r"\emph{", r"\caption{", r"\section{", r"\subsection{",
                 r"\noindent", r"\textbf{", r"\footnote{"):
        if [t.count(mark) for t in first] != [t.count(mark) for t in second]:
            raise ValueError("Chromatic prose structure differs")
    for pat in (r"\\(?:text|hbox)\{[^{}]*\}", r"\\input\{[^{}]*\}", r"\\cite\[[^]]+\]",
                r"\\(?:begin|end)\{(?:lemma|proposition|theorem|corollary|proof|example|figure|remark)\}"):
        if [re.findall(pat, t) for t in first] != [re.findall(pat, t) for t in second]:
            raise ValueError("Chromatic predicate, environment or input differs")
    return source


def ramsey5_words(s):
    """0313. Keep the original symbols in predicates, diagram nodes and citations."""
    for en, zh in (
        (r"\hbox{ and }", r"\hbox{ 且 }"),
        (r"\text{each slot domain}", r"\text{每个槽位的取值域}"),
        (r"\text{ an earlier expensive position}", r"\text{ 是先前的高代价位置}"),
        (r"\text{open bands}", r"\text{开带}"),
        (r"\text{integer bands}", r"\text{整数带}"),
        (r"\text{and}", r"\text{且}"),
        (r"\text{ good}", r"\text{ 均为好点}"),
        (r"\text{test is produced}", r"\text{生成了检验}"),
        (r"\text{prior data}", r"\text{先前数据}"),
        (r"\text{ready}", r"\text{已就绪}"),
        (r"\text{nonzero projective restrictions with at least \(l\) lifts in \(U_T\)}",
         r"\text{至少有 \(l\) 个提升属于 \(U_T\) 的非零射影限制}"),
        (r"\text{fewer than }", r"\text{有不足 }"),
        (r"\text{ of the sampled restrictions annihilate }x", r"\text{ 个抽到的限制在 }x\text{ 处取零}"),
        (r"\text{batch }r\text{ has no point of }", r"\text{第 }r\text{ 批未命中 }"),
        (r"\hbox{outside at most }", r"\hbox{除至多 }"),
        (r"\hbox{ ambient points}", r"\hbox{ 个环境空间中的点外}"),
        (r"\text{ typical}", r"\text{ 为典型超平面}"),
        (r"\text{ is outside-own empty}", r"\text{ 在自身集外没有样本点}"),
    ):
        s = s.replace(en, zh)

    def locator(m):
        t = re.sub(r"Section~([0-9.]+)", r"第~\1 节", m[1])
        for en, zh in (("Theorem", "定理"), ("Lemma", "引理"),
                       ("Claim", "断言"), (" and ", " 和 ")):
            t = t.replace(en, zh)
        return r"\cite[" + t + "]"

    s = re.sub(r"\\cite\[([^]]+)\]", locator, s)
    if r"\begin{tikzpicture}" in s:
        for en, zh in (
            (r"Pivot window\\inherited $(U_A,U_B)$\\construct $U_A',U_B'$",
             r"枢轴窗口\\继承 $(U_A,U_B)$\\构造 $U_A',U_B'$"),
            (r"Earlier windows\\inherit $(U_A',U_B)$", r"较早的窗口\\继承 $(U_A',U_B)$"),
            (r"Later windows\\inherit $(U_A,U_B')$", r"较晚的窗口\\继承 $(U_A,U_B')$"),
            (r"Pivot middle targets\\must lie in $U_A'\times U_B'$",
             r"枢轴窗口的中段目标\\必须落在 $U_A'\times U_B'$ 中"),
        ):
            s = s.replace(en, zh)
    return s


def ramsey5_paper(name, src, tr):
    """0313. Check predicates, citation locators and the window diagram in reading order."""
    from limit_cycles import events
    a = source = ramsey5_words(src)
    b = tr
    if name == "paper.tex":
        def abstract(s):
            return s[s.index(r"\begin{abstract}"):s.index(r"\end{abstract}")]
        a, b = abstract(a), abstract(b)
    for pat in (TIKZ, re.compile(r"\\begin\{tabular\}.*?\\end\{tabular\}", re.S)):
        if [tokens(v) for v in pat.findall(a)] != [tokens(v) for v in pat.findall(b)]:
            raise ValueError("Ramsey5 diagram or table differs")
    first, second = paragraphs(a), paragraphs(b)
    if [events(t) for t in first] != [events(t) for t in second]:
        raise ValueError("Ramsey5 formula or reference sequence differs")
    for mark in (r"\item", r"\emph{", r"\caption{", r"\section{", r"\subsection{",
                 r"\noindent", r"\textbf{", r"\footnote{", r"\paragraph{"):
        if [t.count(mark) for t in first] != [t.count(mark) for t in second]:
            raise ValueError("Ramsey5 prose structure differs")
    for pat in (r"\\(?:text|hbox)\{[^{}]*\}", r"\\input\{[^{}]*\}", r"\\cite\[[^]]+\]",
                r"\\(?:begin|end)\{(?:lemma|proposition|theorem|corollary|proof|quote|figure|remark)\}"):
        if [re.findall(pat, t) for t in first] != [re.findall(pat, t) for t in second]:
            raise ValueError("Ramsey5 predicate, environment or input differs")
    return source


def fixed_ramsey_words(s):
    """0314. Translate predicates and locator words, keeping their arguments in order."""
    for en, zh in (
        (r"\hbox{ and }", r"\hbox{ 且 }"),
        (r"\hbox{and}", r"\hbox{且}"),
        (r"\text{occupancy}", r"\text{占用数}"),
        (r"\text{ an even integer chosen deterministically}", r"\text{ 为按确定规则选取的偶数}"),
        (r"\text{the test is produced and its ambient test excludes }",
         r"\text{生成了检验且相应的环境检验排除 }"),
        (r"\text{ has no sample in any batch}", r"\text{ 在每一批中均未被命中}"),
        (r"\text{ typical}", r"\text{ 为典型超平面}"),
        (r"\text{ empty in the batch}", r"\text{ 在该批中未被命中}"),
        (r"\text{domain of }F_i\text{ given }\mathsf C",
         r"F_i\text{ 在给定 }\mathsf C\text{ 时的取值域}"),
        (r"\text{ is allowed}", r"\text{ 是允许的}"),
        (r"\text{an open band}", r"\text{开带}"),
        (r"\text{an integer band}", r"\text{整数带}"),
        (r"\text{a high class, with }", r"\text{高秩类，此时 }"),
        (r"\text{open}", r"\text{开带}"),
        (r"\text{integer}", r"\text{整数带}"),
        (r"\text{high}", r"\text{高秩类}"),
        (r"\text{ in a representative block}", r"\text{ 在代表块中}"),
        (r"\text{ a first point}", r"\text{ 为第一点}"),
        (r"\text{ good}", r"\text{ 均为好点}"),
        (r"\text{domain of each slot}", r"\text{每个槽位的取值域}"),
        (r"\text{domain of each slot of }F'", r"F'\text{ 各槽位的取值域}"),
        (r"{\rm good}", r"\text{为好点}"),
        (r"\text{readiness data}", r"\text{就绪时的数据}"),
        (r"\text{exposure}", r"\text{已揭示的信息}"),
    ):
        s = s.replace(en, zh)

    def locator(m):
        t = re.sub(r"Section~([0-9.]+)", r"第~\1 节", m[1])
        proof = t.startswith("proof of ")
        t = t.removeprefix("proof of ")
        for en, zh in (("Theorems", "定理"), ("Theorem", "定理"), ("Lemma", "引理"),
                       ("Claim", "断言"), ("Corollary", "推论"), ("Proposition", "命题"),
                       (" and ", " 和 "), (" and~", " 和~"), (", ", "，")):
            t = t.replace(en, zh)
        return r"\cite[" + t + (" 的证明" if proof else "") + "]"

    s = re.sub(r"\\cite\[([^]]+)\]", locator, s)
    if r"\begin{tikzpicture}" in s:
        for en, zh in (
            ("Description", "描述"), ("Input domains", "输入取值域"),
            ("First validation", "第一次验证"), ("Second validation", "第二次验证"),
            ("Selected row in", "选出的行取自"), ("Test candidates in", "候选点检验范围"),
            ("Output", "输出"), ("pivot window", "枢轴窗口"), ("inherited", "继承"),
            ("earlier windows", "较早的窗口"), ("later windows", "较晚的窗口"),
            (r"test from \(B\)", r"由 \(B\) 作检验"),
            (r"test from \(A\)", r"由 \(A\) 作检验"),
        ):
            s = s.replace(en, zh)
    return s


def fixed_ramsey_paper(name, src, tr):
    """0314. Compare events, labels, predicates and both diagrams, including edge text."""
    from limit_cycles import events
    a = source = fixed_ramsey_words(src)
    b = tr
    if name == "main.tex":
        def abstract(s):
            return s[s.index(r"\begin{abstract}"):s.index(r"\end{abstract}")]
        a, b = abstract(a), abstract(b)
    if [tokens(v) for v in TIKZ.findall(a)] != [tokens(v) for v in TIKZ.findall(b)]:
        raise ValueError("Fixed Ramsey diagram differs")
    left, right = paragraphs(a), paragraphs(b)
    if [events(t) for t in left] != [events(t) for t in right]:
        raise ValueError("Fixed Ramsey formula or reference sequence differs")
    for mark in (r"\item", r"\emph{", r"\caption{", r"\section{", r"\subsection{",
                 r"\noindent", r"\textbf{", r"\footnote{", r"\paragraph{"):
        if [t.count(mark) for t in left] != [t.count(mark) for t in right]:
            raise ValueError("Fixed Ramsey prose structure differs")
    for pat in (r"\\(?:text|hbox)\{[^{}]*\}", r"\\input\{[^{}]*\}", r"\\cite\[[^]]+\]",
                r"\\(?:begin|end)\{(?:lemma|proposition|theorem|corollary|proof|figure|enumerate)\}"):
        if [re.findall(pat, t) for t in left] != [re.findall(pat, t) for t in right]:
            raise ValueError("Fixed Ramsey predicate, environment or input differs")
    return source


def fixed_ramsey_loader(text):
    # The only hook in 0314's three-line BibTeX loader sets item spacing.
    if text.strip() != "\n".join((r"\bibliographystyle{plain}",
                                 r"\AddToHook{cmd/thebibliography/after}{\setlength{\itemsep}{2pt}}",
                                 r"\bibliography{references}")):
        raise ValueError("Unexpected Fixed Ramsey bibliography loader")
    return text


def hypercube_words(s):
    """0315. Bilingual predicates, citation locators, and labels of the two diagrams."""
    for en, zh in {
        r"\mathrm{ties}": r"\text{平局裁决}",
        r"j\ {\rm outer}": r"j\text{ 为外部比特}",
        r"\mathrm{free}": r"\text{空闲}",
        r"\mathrm{free\ before}\ j": r"\text{在第 }j\text{ 步前空闲}",
        r"\mathrm{queried}": r"\text{为查询行}",
        r"\mathrm{bad\ leaf}": r"\text{为坏叶事件}",
        r"\mathrm{active\ in}\ E": r"\text{在 }E\text{ 中活跃}",
        r"\mathrm{free\ in\ background}": r"\text{在背景中空闲}",
        r"\mathrm{adjusted}": r"\text{已调整}",
        r"\mathrm{fallback}": r"\text{后备}",
        r"\mathrm{records}": r"\text{记录}",
        r"\mathrm{raw\ anchors}": r"\text{原始锚点}",
        r"\mathrm{raw\ tags}": r"\text{原始标记}",
        r"\rm raw\ future": r"\text{后续原始抽样}",
        r"\rm raw\ centers": r"\text{原始中心}",
        r"\rm local\ tests": r"\text{局部检验}",
        r"{\rm tilted\ by}\ D(J)^2": r"\text{按 }D(J)^2\text{ 倾斜}",
        r"\rm independent\ roles": r"\text{各角色独立}",
        r"{\rm in\ the\ cell}": r"\text{在该单元中}",
        r"{\rm queried}": r"\text{为查询行}",
        r"{\rm permitted}": r"\text{允许}",
        r"{\rm typical}": r"\text{典型}",
        r"\rm fresh\ cells": r"\text{新抽取的单元}",
        r"{\rm chosen}": r"\text{被选中}",
        r"{\rm in\ the\ palette\ of}\ v": r"\text{在 }v\text{ 的调色板中}",
        r"{\rm in\ assigned\ palette}": r"\text{在分配的调色板中}",
        r"{\rm iid\ uniform\ on}\ X_i": r"\text{在 }X_i\text{ 上独立均匀分布}",
        r"\rm next\ exception": r"\text{下一次例外}",
        r"h(v)=0\text{ and }c\text{ is selected}": r"h(v)=0\text{ 且 }c\text{ 被选中}",
        r"y\text{ and }y'\text{ are good for }I": r"y\text{ 和 }y'\text{ 对 }I\text{ 都是好的}",
        r"x\text{ an entry of }W_{c,g'}": r"x\text{ 为 }W_{c,g'}\text{ 的分量}",
        r"x\text{ hits every coordinate of }\Theta_u": r"x\text{ 命中 }\Theta_u\text{ 的每个坐标}",
        r"\text{valid proxy presentation of }\mathfrak d": r"\text{有效地给出 }\mathfrak d\text{ 的代理表示}",
        r"\text{for every internal star incident to }g": r"\text{对与 }g\text{ 关联的每个内部星}",
        r"\text{some constraint touching }g\text{ fails}": r"\text{某个涉及 }g\text{ 的约束不成立}",
        r"D\text{ tilted by }D(J)^2": r"D\text{ 按 }D(J)^2\text{ 倾斜}",
        r"\text{and hidden tuples in }B_{\rm grid}(t,3)": r"\text{以及 }B_{\rm grid}(t,3)\text{ 内的隐藏元组}",
        r"\text{at widths } \alpha n,\ n^{x_*},\text{ in either order}": r"\text{宽度为 } \alpha n,\ n^{x_*},\text{ 次序任意}",
    }.items():
        s = s.replace(en, zh)
    terms = {
        " and every fresh trial has ": " 且每次重新试验都发生 ",
        " conflicting": " 冲突",
        " disjoint failed sets": " 个互不相交的失败集",
        " fails a test": " 未通过某项检验",
        " for all ": " 对所有 ",
        " for every ": " 对每个 ",
        " for some ": " 对某个 ",
        " high": " 为高状态",
        " hits ": " 命中 ",
        " in bucket ": " 属于桶 ",
        " in the assigned palette and ": " 均属于所分配的调色板且属于 ",
        " in the same cell": " 且在同一单元中",
        " is assigned at every queried ": " 被分配给每个查询的 ",
        " is boundary": " 在边界上",
        " is typical": " 典型",
        " low": " 为低状态",
        " on ": " 定义在 ",
        " ordinary": " 为普通行",
        " present": " 出现",
        " queried": " 为查询行",
        " selected": " 被选中",
        " tilt": " 倾斜",
        " with ": " 满足 ",
        "Requirement 1 fails": "条件 1 不成立",
        "Requirements 1 and 2 hold": "条件 1 和 2 成立",
        "Requirements 1 and 2 hold but a true-hit conclusion fails": "条件 1 和 2 成立但某个真实命中结论不成立",
        r"\(n\) disjoint bad lists at a cell": r"某单元处有 \(n\) 个互不相交的坏列表",
        "active centers counted": "计数的活跃中心",
        "adjacent slices, radius ": "相邻切片，半径 ",
        "against ": "相对于 ",
        "and": "且",
        "and their hidden inputs lie in ": "而其隐藏输入位于 ",
        "at high states": "在高状态下",
        "at least ": "至少有 ",
        r"at least \(h/2\) coordinates lie in ": r"至少有 \(h/2\) 个坐标落在 ",
        "at low states": "在低状态下",
        "avoid nonneighbors": "避开所有非邻居",
        "bounded case, fixed ": "有界情形，固定 ",
        "center arrays": "中心数组",
        "center tuples": "中心元组",
        "cluster": "簇型",
        "cluster mode": "簇模式",
        "cross coordinates": "交叉坐标",
        "descriptors": "描述符",
        "direct": "直接型",
        "direct bias": "直接偏倚",
        "every ": "任取 ",
        "external": " 为外部的",
        "external late neighbors": "外部后期邻点",
        "final targets": "最终目标",
        "for": "当",
        "for a cross hit": "交叉命中时",
        "for all ": "对所有 ",
        "for an own hit": "自身命中时",
        "for each ": "对每个 ",
        "for each internal ": "对每个内部的 ",
        "for every ": "对每个 ",
        "for every integer ": "对每个整数 ",
        "for every label ": "对每个标签 ",
        "for every retained first-side label ": "对第一侧保留的每个标签 ",
        "for matching primary and mode": "主变量与模式均匹配时",
        "fresh own-cell tape": "本单元的新随机带",
        "fresh targets": "重新抽样的目标",
        "from coarse observations": "来自粗观测",
        "from hidden scalars": "来自隐藏标量",
        "from labels and the denominator": "来自标签与分母",
        "from tuple tags": "来自元组标记",
        "giant": "出现巨型失败",
        "have both colors of density ": "则两种颜色的密度均 ",
        "hits ": "命中 ",
        "independently": "相互独立",
        "large-interaction contribution": "大相互作用的贡献",
        "level zero": "第零层",
        "load gate": "负载门事件",
        "local gate": "局部门事件",
        "matching primary": "主变量匹配",
        "mean": "均值",
        "nonmatching primary": "主变量不匹配",
        "observed entries ": "观测到的分量 ",
        "on ": "在 ",
        "otherwise": "其余情形",
        "own": " 为自身的",
        "own pool": "自身的池",
        "pattern ": "模式 ",
        "pools": "各池",
        "predictive failure": "预测失败",
        "predictive success": "预测成功",
        "previous successful entries": "此前成功的分量",
        "private child failure": "子路径在专属区域内失败",
        "root choices": "根的选法",
        "same slice, radius ": "同一切片，半径 ",
        "side data": "辅助数据",
        "slice and cell gates": "切片和单元的门事件",
        "specified pairs, full run": "指定的各对，运行完毕",
        "successful key history": "成功的键历史",
        "there are ": "存在 ",
        "tree edges": "树边",
        "two remaining edges": "余下的两条边",
        "upper threshold": "上阈值",
    }
    locators = {
        "Corollary~1.2": "推论~1.2",
        "Corollary~1.3": "推论~1.3",
        "Corollary~1.4": "推论~1.4",
        "Corollary~4.2": "推论~4.2",
        "Introduction": "引言",
        "Lemmas~2.1--2.2": "引理~2.1--2.2",
        "Lemma~1": "引理~1",
        "Lemma~2.1": "引理~2.1",
        "Lemma~3": "引理~3",
        "Lemma~4.3 and Section~7": "引理~4.3 和第~7 节",
        "Properties~(P1)--(P3)": "性质~(P1)--(P3)",
        "Sections~1, 5 and~6": "第~1、5 和~6 节",
        "Sections~3--4": "第~3--4 节",
        "Sections~4--5": "第~4--5 节",
        "Section~1": "第~1 节",
        "Section~2": "第~2 节",
        "Section~2.2": "第~2.2 节",
        "Section~3": "第~3 节",
        "Section~4": "第~4 节",
        "Section~4, Lemma~11": "第~4 节，引理~11",
        "Theorem~1": "定理~1",
        "Theorem~1.1": "定理~1.1",
        "Theorem~2.2": "定理~2.2",
    }
    s = re.sub(r"\\text\{([^{}]*)\}", lambda m: r"\text{" + terms.get(m[1], m[1]) + "}", s)
    s = re.sub(r"\\cite\[([^]]+)\]", lambda m: r"\cite[" + locators.get(m[1], m[1]) + "]", s)
    if r"\begin{tikzpicture}" in s:
        for en, zh in {
            "Hypothetical counterexamples (Section~\\ref{sec:reduction-and-notation}):\\\\\n   $n\\to\\infty$, $C_n=N/2^n\\to\\infty$, $N\\le n2^n$":
                "假定的反例（第~\\ref{sec:reduction-and-notation} 节）\\\\\n   $n\\to\\infty$, $C_n=N/2^n\\to\\infty$, $N\\le n2^n$",
            "Weighted densities are close to $1/2$ at small widths\\\\\n   after excluding configurations that yield a cube\\\\\n   (Sections~\\ref{sec:bias-versus-purity-at-power-widths}--\\ref{sec:a-small-power-key-grid})":
                "排除能给出立方体的构型后，\\\\\n   在小宽度下加权密度接近 $1/2$\\\\\n   （第~\\ref{sec:bias-versus-purity-at-power-widths}--\\ref{sec:a-small-power-key-grid} 节）",
            "Density bounds extend to unequal\\\\\n   widths on the two host sides\\\\\n   (Sections~\\ref{sec:asymmetric-pure-patches-under-2}--\\ref{sec:intermediate-powers-of-bias})":
                "密度界推广至宿主图两侧\\\\\n   宽度不等的情形\\\\\n   （第~\\ref{sec:asymmetric-pure-patches-under-2}--\\ref{sec:intermediate-powers-of-bias} 节）",
            "Full-dimensional cluster patches\\\\\n   are excluded\n   (Section~\\ref{sec:full-dimensional-cluster-patches})":
                "排除满维簇片区\\\\\n   （第~\\ref{sec:full-dimensional-cluster-patches} 节）",
            "Discrepancy holds at a small linear width on either side\\\\\n   and a power width on the other\\\\\n   (Sections~\\ref{sec:jump-to-large-bias-only-at-linear-budget}--\\ref{sec:the-two-deep-orientations-some-estimates})":
                "任一侧取小系数线性宽度、另一侧取幂次宽度时偏差界成立\\\\\n   （第~\\ref{sec:jump-to-large-bias-only-at-linear-budget}--\\ref{sec:the-two-deep-orientations-some-estimates} 节）",
            "Disjoint host patches of one color and orientation\\\\\n   receive subcubes specified by initial coordinates\\\\\n   (Sections~\\ref{sec:patch-tiling-under-9}--\\ref{sec:internal-solver-and-profiles-for-these-tilings})":
                "把由起始坐标确定的子立方体分配给\\\\\n   颜色和定向相同、互不相交的宿主图片区\\\\\n   （第~\\ref{sec:patch-tiling-under-9}--\\ref{sec:internal-solver-and-profiles-for-these-tilings} 节）",
            "Larger gains (Section~\\ref{sec:high-modes-of-the-tiling})\\\\\n   Odd labels are assigned injectively\\\\\n   Even column sums give Hall":
                "增益较大（第~\\ref{sec:high-modes-of-the-tiling} 节）\\\\\n   以单射方式分配奇侧标签\\\\\n   偶侧列和给出霍尔条件",
            "Smaller gains (Sections~\\ref{sec:low-modes-geometry-and-cell-states}--\\ref{sec:late-dynamics-and-its-transfer-problem})\\\\\n   Preserve lists through late assignments\\\\\n   Joint pair bounds give Hall":
                "增益较小（第~\\ref{sec:low-modes-geometry-and-cell-states}--\\ref{sec:late-dynamics-and-its-transfer-problem} 节）\\\\\n   在后期分配中保留候选列表\\\\\n   候选对的联合界给出霍尔条件",
            "A monochromatic copy of $Q_n$: contradiction\\\\\n   Hence $\\sup_{n\\ge0}R(Q_n)/2^n<\\infty$":
                "出现 $Q_n$ 的单色副本，矛盾\\\\\n   故 $\\sup_{n\\ge0}R(Q_n)/2^n<\\infty$",
            "Specified endpoint pairs on a completed run\\\\\n   Retain the events that each stage is reached and each pair test holds":
                "运行完成时指定的各对端点\\\\\n   保留到达每个阶段且每项成对检验成立的事件",
            "Independent reference outputs within each late class,\\\\\n   conditional on its entering history":
                "在进入各后期类时的历史给定的条件下，\\\\\n   该类内相互独立的参照输出",
            "Initial assignment conditioned to avoid terminal failures\\\\\n   Evaluate \\(\\mathbf1_{\\mathcal G}\\Phi(S_{\\rm fin})\\)":
                "以避开终端失败事件为条件的初始分配\\\\\n   计算 \\(\\mathbf1_{\\mathcal G}\\Phi(S_{\\rm fin})\\)",
            "Initial assignment before conditioning on terminal avoidance\\\\\n   Use permutation pools and finite resampling; retain \\(\\mathcal G\\)":
                "以避开终端失败事件为条件之前的初始分配\\\\\n   使用置换池和有限次重抽样，保留 \\(\\mathcal G\\)",
            "Independent fresh cell states given the same fixed pools\\\\\n   Use the calibrated cell strategies; retain \\(\\mathcal G\\)":
                "给定同一组固定的池，独立地重新抽取单元状态\\\\\n   使用校准后的单元策略，保留 \\(\\mathcal G\\)",
            "Fresh cell states with independent uniform pool slots\\\\\n   Retain individual pool typicality \\(\\mathcal T\\)":
                "各池的槽位独立均匀抽取时新抽取的单元状态\\\\\n   保留各池分别典型的条件 \\(\\mathcal T\\)",
            "Bound the late outputs one class at a time, in reverse order\\\\\n   Proposition~\\ref{prop:late-assignment}":
                "按逆序逐类估计后期输出的上界\\\\\n   命题~\\ref{prop:late-assignment}",
            "Integrate pair-hit factors with their side-data gates\\\\\n   Bound~\\eqref{eq:source-27}":
                "连同辅助数据的门指示量对成对命中因子积分\\\\\n   估计式~\\eqref{eq:source-27}",
            "Conditioned expectation is at most\\\\\n   \\(1+o(1)\\) times its preconditioning value\\\\\n   Proposition~\\ref{prop:terminal-avoidance}":
                "条件期望至多为原值的 \\(1+o(1)\\) 倍\\\\\n   命题~\\ref{prop:terminal-avoidance}",
            "Bound the same nonnegative test by fresh sampling at fixed pools\\\\\n   Proposition~\\ref{prop:initial-resampling-comparison}":
                "固定池，重抽样给出同一非负检验的上界\\\\\n   命题~\\ref{prop:initial-resampling-comparison}",
            "First weaken \\(\\mathcal G\\) to \\(\\mathcal T\\), then compare slots\\\\\n   Lemma~\\ref{lem:late-classes-cells}":
                "先将 \\(\\mathcal G\\) 弱化为 \\(\\mathcal T\\)，再比较槽位\\\\\n   引理~\\ref{lem:late-classes-cells}",
        }.items():
            s = s.replace(en, zh)
    return s


def hypercube_paper(name, src, tr):
    """0315. Compare formula and reference order within each blank-line block."""
    from limit_cycles import events
    if name == "sections/proof-inputs.tex" and src != tr:
        raise ValueError("Hypercube section order differs")
    if name == "references.tex":
        for x, y in zip(paragraphs(src), paragraphs(tr)):
            if BIB.search(x):
                titles = TITLE.findall(y)
                if len(titles) != 1 or features(titles[0])["inline"] != features(x)["inline"]:
                    raise ValueError("Hypercube bibliography title math differs")
        return src
    a = source = hypercube_words(src)
    b = tr
    if name == "main.tex":
        def abstract(s):
            return s[s.index(r"\begin{abstract}"):s.index(r"\end{abstract}")]
        a, b = abstract(a), abstract(b)
    if [tokens(v) for v in TIKZ.findall(a)] != [tokens(v) for v in TIKZ.findall(b)]:
        raise ValueError("Hypercube diagram differs")
    left, right = paragraphs(a), paragraphs(b)
    if [events(t) for t in left] != [events(t) for t in right]:
        raise ValueError("Hypercube formula or reference sequence differs")
    for mark in (r"\item", r"\emph{", r"\caption{", r"\section{", r"\subsection{",
                 r"\noindent", r"\textbf{", r"\footnote{", r"\paragraph{",
                 r"\toprule", r"\midrule", r"\bottomrule", r"\endfirsthead",
                 r"\endhead", r"\endfoot", r"\endlastfoot", "&"):
        if [t.count(mark) for t in left] != [t.count(mark) for t in right]:
            raise ValueError("Hypercube prose or table structure differs")
    for pat in (r"\\text\{[^{}]*\}", r"\\input\{[^{}]*\}", r"\\cite\[[^]]+\]",
                r"\\(?:begin|end)\{[^{}]+\}"):
        if [re.findall(pat, t) for t in left] != [re.findall(pat, t) for t in right]:
            raise ValueError("Hypercube predicate, environment or input differs")
    return source


def thin_tree_words(s):
    """0318. Only the prose of predicates, locators and diagram nodes changes."""
    for en, zh in (
        (r"\text{for every }", r"\text{对任意 }"),
        (r"\text{for every partition }\mathcal P\text{ of }V(H)",
         r"\text{对任意划分 }\mathcal P\text{（顶点集为 }V(H)\text{）}"),
        (r"\text{ for }\varnothing\ne S\subsetneq V",
         r"\text{ 对任意 }\varnothing\ne S\subsetneq V\text{ 成立}"),
        (r"\text{for every marked }A", r"\text{对每个已标记的 }A"),
        (r"\hbox{for all }", r"\hbox{对所有 }"),
        (r"\hbox{ and }", r"\hbox{ 和 }"),
        (r"\text{ for every }s\in[0,\infty)^m", r"\text{ 对任意 }s\in[0,\infty)^m\text{ 成立}"),
        (r"\text{ is fresh}", r"\text{ 为新对象}"),
        (r"\text{ is old}", r"\text{ 为旧对象}"),
        (r"\text{ already processed}", r"\text{ 已处理}"),
        (r"\text{if }", r"\text{若 }"),
        (r"\text{if $B$ is nonavoiding}", r"\text{若 $B$ 为非回避型}"),
        (r"\text{if $B$ is avoiding}", r"\text{若 $B$ 为回避型}"),
        (r"\hbox{or}", r"\hbox{或}"),
        (r"\text{ is a strict descendant of }t", r"\text{ 是 }t\text{ 的真后代}"),
        (r"\text{ for some }j<i", r"\text{ 对某个 }j<i\text{ 成立}"),
        (r"\text{ is noninsertable by }s", r"\text{ 因 }s\text{ 而不可插入}"),
        (r"\text{ is an original ball of the current family }\mathcal F_\ell",
         r"\text{ 是当前族 }\mathcal F_\ell\text{ 的原始球}"),
        (r"\text{ is nonavoiding and is not such an original ball}",
         r"\text{ 为非回避型且不是这样的原始球}"),
        (r"\text{ is avoiding}", r"\text{ 为回避型}"),
        (r"\text{ for some }v\in S_i", r"\text{ 对某个 }v\in S_i\text{ 成立}"),
        (r"\text{ for some }u\in U", r"\text{ 对某个 }u\in U\text{ 成立}"),
        (r"\text{none}", r"\text{无}"),
        (r"\text{ is a proper descendant of }t", r"\text{ 是 }t\text{ 的真后代}"),
    ):
        s = s.replace(en, zh)
    for en, zh in (
        ("Appendix~F", "附录~F"), ("Appendix~F, Claims~F.3--F.4", "附录~F，断言~F.3--F.4"),
        ("Corollary~1.8", "推论~1.8"), ("Lemma~6.4", "引理~6.4"),
        ("Proposition~7.1 and Section~7.1", "命题~7.1 和第~7.1 节"),
        ("Proposition~7.2 and Section~7.2", "命题~7.2 和第~7.2 节"),
        ("Section~1.6", "第~1.6 节"), ("Section~2.2", "第~2.2 节"),
        ("Theorem~1", "定理~1"), ("Theorem~1.4", "定理~1.4"),
        ("Theorem~3.5", "定理~3.5"), ("Theorem~5.1", "定理~5.1"),
        ("Theorem~3.5, printed p.~22", "定理~3.5，印刷版第~22 页"),
    ):
        s = s.replace(r"\cite[" + en + "]", r"\cite[" + zh + "]")
    if r"\begin{tikzpicture}" in s:
        s = s.replace("Selected threshold partitions: fine to coarse", "选定的阈值划分（由细到粗）")
        for i in ("i", "{i+1}"):
            p = r"$\mathcal P_" + i + "$"
            s = s.replace("parts of " + p, p + " 的各部分")
    return s


def graph_threshold_words(s):
    """0320. Translate the mathematical predicates and bibliographic locators."""
    for a, b in (
            (r"\text{ contains a copy of }J", r"\text{ 包含 }J\text{ 的一个副本}"),
            (r"\text{ has a cover }", r"\text{ 有一个覆盖 }"),
            (r"\text{ with }", r"\text{ 使得 }"),
            (r"\text{with}", r"\text{且}"),
            (r"\text{ for every }", r"\text{ 对任意 }"),
            (r"\text{ satisfies }", r"\text{ 满足 }"),
            (r"\text{ does not satisfy }", r"\text{ 不满足 }"),
            (r"\text{ on }Y", r"\text{ 在 }Y\text{ 上}")):
        s = s.replace(a, b)
    for a, b in (("Claim~3.9", "断言~3.9"),
                 ("Claim~3.9 and Section~6", "断言~3.9 和第~6 节"),
                 ("Claim~6.2", "断言~6.2"), ("Claim~6.6", "断言~6.6"),
                 ("Conjecture~7.1", "猜想~7.1"), ("Section~8", "第~8 节"),
                 ("Theorems~1.12--1.13", "定理~1.12--1.13"),
                 ("Theorem~1.1", "定理~1.1")):
        s = s.replace(r"\cite[" + a + "]", r"\cite[" + b + "]")
    return s


def graph_threshold_paper(src, tr):
    """Match the abstract and each paragraph through the last proof of 0320."""
    from limit_cycles import events

    def parts(s):
        abstract = s[s.index(r"\begin{abstract}"):s.index(r"\end{abstract}")]
        body = s[s.index(r"\section{"):s.rindex(r"\end{proof}") + len(r"\end{proof}")]
        return paragraphs(abstract) + paragraphs(body)

    source = graph_threshold_words(src)
    a, b = parts(source), parts(tr)
    if [events(x) for x in a] != [events(x) for x in b]:
        raise ValueError("Threshold decomposition formula or reference sequence differs")
    for mark in (r"\section{", r"\subsection{", r"\subsection*{", r"\paragraph{",
                 r"\emph{", r"\item", r"\footnote{"):
        if [x.count(mark) for x in a] != [x.count(mark) for x in b]:
            raise ValueError("Threshold decomposition prose structure differs")
    for pat in (r"\\(?:begin|end)\{[a-zA-Z*]+\}", r"\\text\{[^{}]*\}", r"\\cite\[[^]]+\]"):
        if [re.findall(pat, x) for x in a] != [re.findall(pat, x) for x in b]:
            raise ValueError("Threshold decomposition predicate, environment or locator differs")
    return source


def constructive_tree_words(s):
    """0319. Map only the text of predicates, citation locators and diagram labels."""
    for en, zh in (
        (r"\hbox{for every partition }", r"\hbox{对任意划分 }"),
        (r"\hbox{for every }", r"\hbox{对任意 }"),
        (r"\hbox{for all }", r"\hbox{对所有 }"),
        (r"\text{ for some }(Y,y)\in\mathcal C", r"\text{ 对某个 }(Y,y)\in\mathcal C\text{ 成立}"),
        (r"\text{for all spanning trees }", r"\text{对所有生成树 }"),
        (r"\text{ contains }", r"\text{ 包含 }"),
        (r"\text{ disjoint spanning trees}", r"\text{ 棵边不交生成树}"),
        (r"\text{for every cut}", r"\text{对任意割}"),
        (r"\text{for all active }", r"\text{对所有活跃的 }"),
        (r"\text{or}", r"\text{或}"),
        (r"\text{ for all }", r"\text{ 对所有 }"),
    ):
        s = s.replace(en, zh)
    for en, zh in (
        ("Claim~4.1", "断言~4.1"),
        ("Conjecture~1.3 and the following discussion", "猜想~1.3 及其后的讨论"),
        ("Corollary~1.8", "推论~1.8"),
        ("Definition~5.1 and Theorem~6.1", "定义~5.1 和定理~6.1"),
        ("Lemma 4.2", "引理~4.2"), ("Lemma B.6", "引理~B.6"), ("Lemma B.9", "引理~B.9"),
        ("Lemmas B.17--B.20", "引理~B.17--B.20"),
        ("Lemma~2.1", "引理~2.1"), ("Lemma~4.3 and its proof", "引理~4.3 及其证明"),
        ("Lemma~4.5", "引理~4.5"), ("Problem~4", "问题~4"),
        ("Proposition B.8", "命题~B.8"),
        ("Propositions B.7, B.8, and B.10", "命题~B.7、B.8 和 B.10"),
        ("Section B.2.2", "第~B.2.2 节"), ("Section B.4.1", "第~B.4.1 节"),
        ("Section B.4.3", "第~B.4.3 节"), ("Sections~5--7", "第~5--7 节"),
        ("Section~1", "第~1 节"), ("Section~2", "第~2 节"),
        ("Section~2.2", "第~2.2 节"), ("Section~4.1", "第~4.1 节"),
        ("Theorem~1", "定理~1"), ("Theorem~14", "定理~14"), ("Theorem~2.5", "定理~2.5"),
        ("Theorem~3.2.1 and its proof", "定理~3.2.1 及其证明"),
        ("Theorem~5.1", "定理~5.1"), ("Theorem~6", "定理~6"), ("Theorem~6.4.9", "定理~6.4.9"),
        ("author full manuscript, Definition~4.1 and Conjecture~6.1",
         "作者完整版手稿，定义~4.1 和猜想~6.1"),
        ("author full manuscript, equation~(3.5) and proof of Lemma~3.1",
         "作者完整版手稿，式~(3.5) 及引理~3.1 的证明"),
        ("full preprint, Proposition~5.1", "完整预印本，命题~5.1"),
        ("full version, Appendix~F", "完整版，附录~F"),
    ):
        s = s.replace(r"\cite[" + en + "]", r"\cite[" + zh + "]")
    if r"\begin{tikzpicture}" in s:
        for en, zh in (
            ("Two realizations of the vertex labels", "顶点标号的两种实现"),
            ("$p_v$ and $Y_v=Up_v$ in Euclidean space", "欧氏空间中的 $p_v$ 和 $Y_v=Up_v$"),
            ("$c_v$ in the profile polytope $Q$", "$c_v$ 位于剖面多面体 $Q$ 中"),
            ("selected vertex labels", "选定的顶点标号"),
            ("Exact radial motion in $Q$", "$Q$ 中的精确径向移动"),
            ("radius $", "半径 $"), ("move inward", "向内移动"),
            ("move outward", "向外移动"), ("length $", "长度 $"),
        ):
            s = s.replace(en, zh)
    return s


def selector_threshold_words(s):
    """0321. Change predicate prose, citation locators and labels in the delay diagram."""
    for en, zh in (
        (r"\text{ is }p\text{-small}", r"\text{ 是 }p\text{-小的}"),
        (r"H\text{ is a minimal member of }\F", r"H\text{ 是 }\F\text{ 的极小成员}"),
        (r"\text{ is bad}", r"\text{ 是坏染色}"),
        (r"\text{ bad}", r"\text{ 为坏染色}"),
        (r"\text{right side of \eqref{sel:cover-cost}}",
         r"\text{式~\eqref{sel:cover-cost} 的右端}"),
        (r"\text{ for all }", r"\text{ 对所有 }"),
        ("{color}", "{颜色}"),
        ("{chosen move}", "{选定的移动}"),
        ("{delay one level}", r"{推迟\;一级}"),
        ("{inside $A_i$}", "{在 $A_i$ 内}"),
        ("{outside $A_i$}", "{在 $A_i$ 外}"),
    ):
        s = s.replace(en, zh)
    for en, zh in (
        ("Conjecture~6.3", "猜想~6.3"),
        ("Corollary~1.8", "推论~1.8"), ("Corollary~3.1", "推论~3.1"),
        ("Corollary~3.5", "推论~3.5"),
        ("Definitions~2.3 and~2.5, Proposition~2.6", "定义~2.3 和~2.5、命题~2.6"),
        ("Definition~6.1", "定义~6.1"), ("Lemma~3.6", "引理~3.6"),
        ("Section~2", "第~2 节"), ("Section~3.1", "第~3.1 节"), ("Section~6", "第~6 节"),
        ("Theorem~1.2", "定理~1.2"), ("Theorem~10", "定理~10"), ("Theorem~3.4", "定理~3.4"),
        ("arXiv version~1, Section~2", "arXiv 第~1 版第~2 节"),
        ("arXiv version~1, Section~3", "arXiv 第~1 版第~3 节"),
        ("arXiv version~1, Theorem~1.2", "arXiv 第~1 版定理~1.2"),
    ):
        s = s.replace(r"\cite[" + en + "]", r"\cite[" + zh + "]")
    return s


def selector_threshold_paper(name, src, tr):
    a = thin_tree_paper(name, src, tr, selector_threshold_words)
    if name == "figures/one-level-delay.tex":
        if len(TIKZ.findall(src)) != 1 or tokens(a) != tokens(tr):
            raise ValueError("Color move or one-level delay differs")
    if name.startswith("sections/"):
        for pattern in (r"\\Needspace\{[^{}]+\}", r"\\textit\{", r"\\operatorname\{Bad\}_2",
                        r"\\text\{[^{}]*\\eqref\{[^{}]+\}[^{}]*\}"):
            if re.findall(pattern, a) != re.findall(pattern, tr):
                raise ValueError("Selector argument structure or predicate differs")
    return a


def discrete_convexity_words(s):
    """0322. Coupling labels, predicates and locators only."""
    for en, zh in (
        (r"\text{ for all }", r"\text{ 对所有 }"),
        (r"\text{ is }p\text{-small}", r"\text{ 是 }p\text{-小的}"),
        (r"\text{ is }(p/C)\text{-small}", r"\text{ 是 }(p/C)\text{-小的}"),
        (r"\text{distinct}", r"\text{两两不同}"),
        ("{row 1}", "{第 1 行}"), ("{row 2}", "{第 2 行}"), ("{row 3}", "{第 3 行}"),
        ("{probability}", "{概率}"),
    ):
        s = s.replace(en, zh)
    for en, zh in (
        ("Conjecture~2.1", "猜想~2.1"), ("Conjecture~7.1", "猜想~7.1"),
        ("Corollaries~1.3--1.4", "推论~1.3--1.4"), ("Corollary~3.1", "推论~3.1"),
        ("Corollary~3.5", "推论~3.5"), ("Corollary~3.5, footnote~3", "推论~3.5，脚注~3"),
        ("Proposition~1.5 and Theorems~1.10--1.13", "命题~1.5 和定理~1.10--1.13"),
        ("Sections~1.1 and~2", "第~1.1 节和第~2 节"),
        ("Sections~2.2 and~4.1", "第~2.2 节和第~4.1 节"),
        ("Sections~6 and~7", "第~6 节和第~7 节"),
        ("Section~2", "第~2 节"), ("Section~2.2", "第~2.2 节"),
        ("Section~4.1", "第~4.1 节"), ("Section~7", "第~7 节"), ("Section~8.4", "第~8.4 节"),
        ("Theorem~1.1", "定理~1.1"), ("Theorem~1.2", "定理~1.2"),
        ("Theorem~1.9", "定理~1.9"), ("Theorem~3.4", "定理~3.4"),
    ):
        s = s.replace(r"\cite[" + en + "]", r"\cite[" + zh + "]")
    return s


def second_kahn_kalai_words(s):
    """0323. Translate predicates and locators. Preserve both directions of conditioning."""
    for en, zh in (
        (r"\text{ for every subgraph }", r"\text{ 对每个子图 }"),
        (r"\text{ for every }", r"\text{ 对每个 }"),
        (r"\text{ or }", r"\text{ 或 }"),
        (r"\text{or}", r"\text{或}"),
        (r"\text{local failure}", r"\text{局部失败}"),
        (r"\mathrm{target}", r"\text{目标}"),
        (r"\mathrm{good}", r"\text{好}"),
        (r"\mathrm{bad}", r"\text{坏}"),
        (r"\text{ is bad}", r"\text{ 是坏节点}"),
        (r"\text{ for some path }P\text{ of }\TT", r"\text{，其中 }P\text{ 是 }\TT\text{ 的某条路径}"),
        (r"Every label below $b$ avoids $A_v(b)$.", r"$b$ 下方的每个标号都与 $A_v(b)$ 不交。"),
        (r"Hence $D_b(W)$ uses only $W\setminus A_v(b)$.",
         r"故 $D_b(W)$ 只用到 $W\setminus A_v(b)$。"),
        (r"The same set $W$ is used at every node.", r"所有节点都使用同一个集合 $W$。"),
    ):
        s = s.replace(en, zh)
    for en, zh in (
        ("Claim~29", "断言~29"),
        ("Equation~(1)", "式~(1)"), ("Equation~(5)", "式~(5)"),
        ("Lemma~2.4", "引理~2.4"), ("Sections~2.1--2.3", "第~2.1--2.3 节"),
        ("Section~3", "第~3 节"), ("Section~3, Lemma~3.1", "第~3 节，引理~3.1"),
        ("Section~4", "第~4 节"), ("Section~6", "第~6 节"),
        ("Theorems~1.2--1.5", "定理~1.2--1.5"), ("Theorems~1.4--1.5", "定理~1.4--1.5"),
        ("Theorem~1", "定理~1"), ("Theorem~1.1", "定理~1.1"),
    ):
        s = s.replace(r"\cite[" + en + "]", r"\cite[" + zh + "]")
    return s


def coboundary_words(s):
    """0324. Translate the three path cases, predicates, figure nodes and locators."""
    for en, zh in (
        (r"\text{if that path lies in $J$ and avoids edge $0$}", r"\text{若该路径位于 $J$ 中且不经过边 $0$}"),
        (r"\text{if that path lies in $J$ and uses edge $0$}", r"\text{若该路径位于 $J$ 中且经过边 $0$}"),
        (r"\text{otherwise}", r"\text{其他情形}"),
        (r"\text{ distinct}", r"\text{ 互不相同}"),
        (r"\text{ for }", r"\text{ 对所有 }"),
        (r"\text{ is upper triangular}", r"\text{ 为上三角矩阵}"),
        (r"\text{(type $0$)}", r"\text{（类型 $0$）}"),
        (r"\text{(type $i$)}", r"\text{（类型 $i$）}"),
        (r"\text{in }\F", r"\text{在 }\F\text{ 中}"),
        (r"\text{is a pro-isomorphism for }", r"\text{ 是 pro-同构，当 }"),
        (r"\text{satisfies}", r"\text{满足}"),
        (r"A face $\tau$ of the block $F*O$", r"面 $\tau$ 属于块 $F*O$"),
        (r"$F$ has $|D|$ vertices; $\dim O=|J|-1$", r"$F$ 有 $|D|$ 个顶点，$\dim O=|J|-1$"),
        (r"$\tau$ omits a vertex of $F$", r"$\tau$ 缺少 $F$ 的某个顶点"),
        (r"$\tau\in\partial F*O$: already present", r"$\tau\in\partial F*O$，此前已有"),
        (r"$\tau=F\cup\sigma$, with $\sigma\in O$", r"$\tau=F\cup\sigma$，其中 $\sigma\in O$"),
        (r"Survives in relative chains; $\sigma=\varnothing$ is allowed", r"在相对链中保留，允许 $\sigma=\varnothing$"),
        (r"A vertex of $F$ is deleted", r"删去 $F$ 的一个顶点"),
        ("The resulting face is zero in relative chains", "所得的面在相对链中为零"),
        (r"A vertex $v$ of $\sigma$ is deleted", r"删去顶点 $v$（属于 $\sigma$）"),
        (r"The resulting face is $F\cup(\sigma\setminus\{v\})$", r"所得的面是 $F\cup(\sigma\setminus\{v\})$"),
    ):
        s = s.replace(en, zh)
    for en, zh in (
        ("Corollary~5.14", "推论~5.14"), ("Corollary~6.10", "推论~6.10"),
        ("Definitions~4.8 and~4.11", "定义~4.8 和~4.11"),
        ("Definition~1.1", "定义~1.1"), ("Definition~4.2", "定义~4.2"),
        ("Definition~4.6", "定义~4.6"), ("Example~4.13", "例~4.13"),
        ("Lemma~5", "引理~5"), ("Problem~1.3", "问题~1.3"),
        ("Sections~2.3--2.5 and~2.14", "第~2.3--2.5 节和第~2.14 节"),
        ("Section~2, pp.~384--385", "第~2 节，第~384--385 页"),
        ("Section~2.5 and Theorem~6.3", "第~2.5 节和定理~6.3"),
        ("Section~4, Proposition~4.4 and Remark~4.6", "第~4 节，命题~4.4 和注~4.6"),
        ("Theorem~0.3, arXiv~v2", "定理~0.3，arXiv~v2"),
        ("Theorem~1.2", "定理~1.2"), ("Theorem~1.9", "定理~1.9"),
        ("Theorem~5.13", "定理~5.13"),
        ("Theorem~II.10A.4 and Remark~II.10A.6", "定理~II.10A.4 和注~II.10A.6"),
    ):
        s = s.replace(r"\cite[" + en + "]", r"\cite[" + zh + "]")
    return s


def ramanujan_words(s):
    """0325. Translate prose in formulae, diagrams, and citation locators."""
    for en, zh in (
        (r"\text{ near }", r"\text{ 靠近 }"),
        (r"\text{ survives}", r"\text{ 存活}"),
        (r"\text{absolute first moment}", r"\text{一阶绝对矩}"),
        (r"\text{after death}", r"\text{终止后}"),
        (r"\text{for every eigenvalue $\lambda$ of }", r"\text{对每个特征值 $\lambda$，所论算子为 }"),
        (r"\text{for every vertex $p$, both signs, and $2e\le w\le2d$}",
         r"\text{对每个顶点 $p$、两种符号及 $2e\le w\le2d$}"),
        (r"\text{has positive probability}", r"\text{具有正概率}"),
        (r"\text{nonspecial survival}", r"\text{非特殊存活}"),
        (r"\text{on }", r"\text{作用空间为 }"),
        (r"\hbox{on }", r"\hbox{作用空间为 }"),
        (r"\hbox{and}", r"\hbox{且}"),
        (r"\text{retained factors}", r"\text{保留的因子}"),
        (r"\text{second moment}", r"\text{二阶矩}"),
        (r"\text{stub embeddings of }", r"\text{半边嵌入，所嵌入的图为 }"),
        (r"\text{when }", r"\text{当 }"),
        (r"\text{while alive}", r"\text{存活时}"),
        (r"\textbf{1. Early pairing}", r"\textbf{1. 初期配对}"),
        (r"Positive signed precisions;\\trace and entry bounds.", r"带符号精度矩阵正定，\\控制迹和矩阵元。"),
        (r"\textbf{2. Separation}", r"\textbf{2. 分离}"),
        (r"Distinct unresolved vertices;\\no short joins or returns.", r"未决顶点各异，\\无短连接路径或短返回路径。"),
        (r"\textbf{3. Boundary completion}", r"\textbf{3. 边界补全}"),
        (r"Small row energies, then entry errors;\\nonconstant spectrum in\\",
         r"先压低行能量，再控制逐项误差，\\非常数谱位于\\"),
        (r"\textbf{4. Local estimates and switches}", r"\textbf{4. 局部估计与换边}"),
        (r"Near-edge mass and typical bulk blocks;\\nonconstant spectrum in $(-s,s)$.",
         r"谱边缘附近的质量与典型主体块，\\非常数谱位于 $(-s,s)$。"),
        (r"\small Original edges", r"\small 原来的边"),
        (r"\small Switched edges", r"\small 换边后的边"),
    ):
        s = s.replace(en, zh)
    for en, zh in (
        ("Conjecture~3.1", "猜想~3.1"), ("Corollary~1.3", "推论~1.3"),
        ("Remarks~3.10 and~3.12", "注~3.10 和~3.12"),
        ("Sections~1.4, 3 and~5", "第~1.4、3 和~5 节"),
        ("Sections~2, 7 and~11", "第~2、7 和~11 节"),
        ("Sections~3 and~5", "第~3 和~5 节"), ("Sections~6 and~8", "第~6 和~8 节"),
        ("Sections~7 and~11", "第~7 和~11 节"), ("Section~2.2", "第~2.2 节"),
        ("Section~3", "第~3 节"), ("Section~4.4, Theorem~3(iii)", "第~4.4 节，定理~3(iii)"),
        ("Section~6, Eq.~(6.2)", "第~6 节，式~(6.2)"),
        ("Section~6, Theorem~6.3", "第~6 节，定理~6.3"), ("Section~I", "第~I 节"),
        ("Theorems~5.3 and~5.5", "定理~5.3 和~5.5"),
        ("Theorem~1.1", "定理~1.1"), ("Theorem~1.2", "定理~1.2"),
        ("Theorem~1.2 and Corollary~2.2", "定理~1.2 和推论~2.2"),
        ("Theorem~1.3", "定理~1.3"), ("Theorem~3(iii)", "定理~3(iii)"),
        ("Theorem~6.1", "定理~6.1"),
    ):
        s = s.replace(r"\cite[" + en + "]", r"\cite[" + zh + "]")
    return s


def monotone_graph_words(s):
    """0337. Preserve the full vector drawing, including all fixed and free edges."""
    for a, b in (
        ("The free coordinate set", "自由坐标集"),
        ("One Fourier support", "一个傅里叶支撑集"),
        ("All displayed edges are free.", "图中画出的边全都自由。"),
        ("Edges wholly outside $B$ are fixed.", "完全在 $B$ 外的边固定。"),
        ("{\\scriptsize survives}", "{\\scriptsize 保留}"),
        (r"fixed\\[-1pt]\scriptsize by $y$", r"由 $y$\\[-1pt]\scriptsize 固定"),
    ):
        s = s.replace(a, b)
    locators = {
        "Chapter~III, Lemma~1": "第~III 章引理~1",
        "Conjecture~1.2": "猜想~1.2",
        "Lemma~2.2": "引理~2.2",
        "Lemma~3": "引理~3",
        "Section~2": "第~2 节",
        "Theorem~1.1": "定理~1.1",
        "arXiv version~2, Lemma~2.7": "arXiv 第~2 版引理~2.7",
        "arXiv version~2, Section~7.4": "arXiv 第~2 版第~7.4 小节",
        "p.~2994": "第~2994 页",
    }

    def locator(m):
        text = " ".join(m[1].split())
        if text in locators.values():
            return m[0]
        if text not in locators:
            raise ValueError("Unknown graph threshold locator")
        return r"\cite[" + locators[text] + "]"
    return re.sub(r"\\cite\[([^]]+)\]", locator, s)


def monotone_graph_paper(name, src, tr):
    if name in ("main.tex", "references.tex"):
        return influence_paper(name, src, tr)
    a = thin_tree_paper(name, src, tr, monotone_graph_words)
    if [tokens(p) for p in PICTURE.findall(a)] != [tokens(p) for p in PICTURE.findall(tr)]:
        raise ValueError("Graph threshold restriction diagram differs")
    for pat in (r"\\(?:ref|eqref)\{[^{}]*\}",
                r"\\(?:E|Var|widehat|rho|chi|Delta|sigma|mu|delta|eta|varepsilon|leftarrow|Pr)\b",
                r"\\(?:begin|end)\{(?:samepage|align\*?|equation\*?|aligned|picture)\}"):
        if re.findall(pat, a) != re.findall(pat, tr):
            raise ValueError("Graph threshold coordinates, notation or references differ")
    return a


def influence_words(s):
    """0336. Only the text of printed locators is translated inside citation commands."""
    locators = {
        "Corollary~4.1": "推论~4.1",
        "Lemma~2.1": "引理~2.1",
        "Lemma~2.2": "引理~2.2",
        "Lemma~3": "引理~3",
        "Lemma~3.1 and Proposition~3.2": "引理~3.1 和命题~3.2",
        "Lemma~3.3": "引理~3.3",
        "Section~5, p.~2999": "第~5 节第~2999 页",
        "Section~7.4": "第~7.4 小节",
        "Theorem~1.2 and Sections~2--3": "定理~1.2 和第~2--3 节",
    }

    def locator(m):
        text = " ".join(m[1].split())
        if text in locators.values():
            return m[0]
        if text not in locators:
            raise ValueError("Unknown influence locator")
        return r"\cite[" + locators[text] + "]"
    return re.sub(r"\\cite\[([^]]+)\]", locator, s)


def influence_paper(name, src, tr):
    if name == "main.tex":
        def macros(t):
            return [line.strip() for line in t.splitlines() if line.startswith((
                r"\newcommand", r"\DeclareMathOperator", r"\numberwithin"))]
        if macros(src) != macros(tr):
            raise ValueError("Influence operators differ")
    if name == "references.tex":
        def entries(t):
            return t.split(r"\end{thebibliography}")[0].split(r"\bibitem")[1:]
        for a, b in zip(entries(src), entries(tr), strict=True):
            old, sep, title = b.partition("译名《")
            if (not sep or a.strip() != old.strip()
                    or features(title)["inline"] != features(a)["inline"]):
                raise ValueError("Influence bibliography or Chinese title formula differs")
        return src
    a = thin_tree_paper(name, src, tr, influence_words)
    if name != "main.tex":
        for pat in (r"\\(?:ref|eqref)\{[^{}]*\}",
                    r"\\(?:E|Var|widehat|rho|chi|Delta|sigma|alpha|varepsilon|leftarrow|Pr)\b",
                    r"\\(?:begin|end)\{(?:align\*?|equation\*?|gathered|aligned)\}"):
            if re.findall(pat, a) != re.findall(pat, tr):
                raise ValueError("Influence coordinates, notation or references differ")
    return a


def matroid_counterexample_words(s):
    """0335. Translate predicates while retaining both matroid indices and all quantifiers."""
    for a, b in (
        (r"\text{ is independent in }M_i.C", r"\text{ 是 }M_i.C\text{ 的独立集}"),
        (r"\text{for every independent }", r"\text{对任意独立集 }"),
        (r"\text{ in }M_0", r"\text{（在 }M_0\text{ 中）}"),
        (r"\text{ and independent }", r"\text{与独立集 }"),
        (r"\text{ in }M_1", r"\text{（在 }M_1\text{ 中）}"),
        (r"\text{ satisfies intersection}", r"\text{ 满足相交性质}"),
        (r"\text{ has a packing/covering partition}", r"\text{ 有填充／覆盖划分}"),
        (r"\text{there is an independent }", r"\text{存在独立集 }"),
        (r"\text{ with }", r"\text{ 使得 }"),
        (r"\text{ dependent}", r"\text{ 相关}"),
        (r"\text{ for some finite }", r"\text{ 对某个有限集 }"),
        (r"\text{ is finite}", r"\text{ 为有限集}"),
        (r"\text{and}", r"\text{且}"),
        (r"\text{or}", r"\text{或}"),
        (r"\text{and }", r"\text{且 }"),
        (r"\text{or }", r"\text{或 }"),
        (r"\text{ is Upper}", r"\text{ 属于上区}"),
        (r"\text{ is Lower}", r"\text{ 属于下区}"),
        (r"\text{otherwise}", r"\text{其余情形}"),
        (r"\text{for every }", r"\text{对每个 }"),
        (r"\text{ has a covering}", r"\text{ 有覆盖}"),
        (r"\text{ has a packing}", r"\text{ 有填充}"),
        ("{outward}", "{向外}"),
        ("{central bundle}", "{中央边束}"),
    ):
        s = s.replace(a, b)
    locators = {
        "Conjectures~5.2 and~6.3": "猜想~5.2 和~6.3",
        "Conjecture~1.3 and Corollary~3.9": "猜想~1.3 和推论~3.9",
        "Definition~1.2 and Proposition~2.2": "定义~1.2 和命题~2.2",
        "Definition~3.5 and Section~7": "定义~3.5 和第~7 节",
        "Proposition~3.6": "命题~3.6",
        "Section~1": "第~1 节",
        "Section~1.1": "第~1.1 小节",
        "Section~7": "第~7 节",
        "Theorems~3.1 and~3.4": "定理~3.1 和~3.4",
        "Theorem~1.2": "定理~1.2",
        "Theorem~1.3": "定理~1.3",
        "Theorem~1.4 and Question~1.5": "定理~1.4 和问题~1.5",
        "Theorem~4.2": "定理~4.2",
        "Theorem~6": "定理~6",
        "Theorem~6 and the proof of Theorem~15": "定理~6 和定理~15 的证明",
    }

    def locator(m):
        text = " ".join(m[1].split())
        if text in locators.values():
            return m[0]
        if text not in locators:
            raise ValueError("Unknown infinite matroid locator")
        return r"\cite[" + locators[text] + "]"
    return re.sub(r"\\cite\[([^]]+)\]", locator, s)


def matroid_counterexample_paper(name, src, tr):
    if name == "paper.tex":
        def macros(t):
            return [line.strip() for line in t.splitlines() if line.startswith((
                r"\newcommand", r"\DeclareMathOperator", r"\numberwithin"))]
        if macros(src) != macros(tr):
            raise ValueError("Infinite matroid preamble differs")
    a = thin_tree_paper("main.tex" if name == "paper.tex" else name, src, tr, matroid_counterexample_words)
    for pat in (r"\\(?:ref|eqref)\{[^{}]*\}", r"\\(?:cl|notin|upharpoonright|rho|triangle|dot|mathop)\b",
                r"\\(?:mathrm|operatorname|mathbb|mathfrak|mathscr|mathcal)\{[^{}]*\}",
                r"\\item\[[^]]*\]", r"\\(?:begin|end)\{description\}"):
        if re.findall(pat, a) != re.findall(pat, tr):
            raise ValueError("Matroid operators, axiom tags or references differ")
    return a


def independent_set_words(s):
    """0334. Preserve admissibility, ordered triangles and figure labels."""
    for a, b in (
        (r"\text{for each fixed }", r"\text{对每个固定的 }"),
        (r"\text{ a triangle}", r"\text{ 为三角形}"),
        (r"\text{for every }", r"\text{对每个 }"),
        (r"\text{ and }", r"\text{ 且 }"),
        (r"\text{and}", r"\text{且}"),
        (r"\text{satisfies}", r"\text{满足}"),
        (r"\hbox{for every $u$}", r"\hbox{对每个 $u$}"),
        (r"\hbox{for each ordered triangle $(u,v,z)$}", r"\hbox{对每个有序三角形 $(u,v,z)$}"),
        ("Before splitting", "分裂前"),
        ("After splitting", "分裂后"),
        (r"split by\\label", r"按标号\\分裂"),
        ("label $y$ at $u$", "标号 $y$（在 $u$ 处）"),
        ("label $z$ at $u$", "标号 $z$（在 $u$ 处）"),
    ):
        s = s.replace(a, b)
    locators = {
        "Corollary~2": "推论~2",
        "Section~2": "第~2 节",
        "Section~3": "第~3 节",
        "Section~3, Lemmas~3.1 and~3.2": "第~3 节引理~3.1 和~3.2",
        "Section~3.3, proof of Theorem~17": "第~3.3 小节定理~17 的证明",
        "Theorems~1 and~3": "定理~1 和~3",
        "Theorems~1.3 and~1.4": "定理~1.3 和~1.4",
        "Theorems~1.4 and~1.6": "定理~1.4 和~1.6",
        "Theorem~1.1": "定理~1.1",
        "Theorem~1.1 and the remark following its proof": "定理~1.1 及其证明之后的注",
        "Theorem~2 and Section~2.1": "定理~2 和第~2.1 小节",
        "Theorem~30 and Corollary~31": "定理~30 和推论~31",
        "p.~314, Equation~(3)": "第~314 页式~(3)",
        "pp.~314--315": "第~314--315 页",
    }

    def locator(m):
        text = " ".join(m[1].split())
        if text in locators.values():
            return m[0]
        if text not in locators:
            raise ValueError("Unknown independent set locator")
        return r"\cite[" + locators[text] + "]"
    return re.sub(r"\\cite\[([^]]+)\]", locator, s)


def independent_set_paper(name, src, tr):
    if name == "preamble.tex":
        def macros(t):
            return [line.strip() for line in t.splitlines() if line.startswith((
                r"\newcommand", r"\DeclareMathOperator", r"\numberwithin"))]
        if macros(src) != macros(tr):
            raise ValueError("Independent set preamble conventions differ")
        return src
    a = thin_tree_paper(name, src, tr, independent_set_words)
    if name == "main.tex":
        return a
    for pat in (r"\\(?:ref|eqref)\{[^{}]*\}", r"\\(?:substack|emph|mathbf|triangle|widetilde|mapsto|stackrel|1)\b",
                r"\\(?:mathrm|operatorname|mathbb|mathcal)\{[^{}]*\}"):
        if re.findall(pat, a) != re.findall(pat, tr):
            raise ValueError("Independent set operators or references differ")
    return a


def correspondence_words(s):
    """0333. Preserve the dyadic classes, activations and splitting incidences."""
    for a, b in (
        (r"\text{for every allowed operation $(g,J)$}", r"\text{对每个容许操作 $(g,J)$}"),
        (r"\text{ contains a bad vertex}", r"\text{ 含坏顶点}"),
        (r"\text{ good}", r"\text{ 为好顶点}"),
        (r"\text{ high}", r"\text{ 为高价顶点}"),
        (r"\text{ low or middle}", r"\text{ 为低价或中价顶点}"),
        (r"\text{ middle}", r"\text{ 为中价顶点}"),
        (r"\text{ is not qualified}", r"\text{ 不合格}"),
        (r"\text{ matching}", r"\text{ 为匹配}"),
        (r"\text{ receives a color}", r"\text{ 被染色}"),
        (r"\text{ retained}", r"\text{ 保留}"),
        (r"\text{or}", r"\text{或}"),
        (r"\text{some size-$m$ matching in $\mathcal E_v$}", r"\text{某个大小为 $m$ 的匹配包含于 $\mathcal E_v$}"),
        (r"\text{has all endpoints activating}", r"\text{且其所有端点都激活}"),
        (r"\text{when $u,v,z$ form a triangle}", r"\text{当 $u,v,z$ 构成三角形时}"),
        ("before splitting at $u$", "在 $u$ 处分裂前"),
        ("each copy retains weight $q_u$", "每个副本保留权重 $q_u$"),
    ):
        s = s.replace(a, b)
    for art, graph in (("", "H_b"), ("", "H"), (" a", "F_b"), (" a", "F'"), (" a", "F")):
        s = s.replace(r"\text{" + art + " triangle of }" + graph,
                      r"\text{ 是 }" + graph + r"\text{ 的三角形}")
    locators = {
        "Chapter~13": "第~13 章",
        "Lemmas~2.2--2.3": "引理~2.2--2.3",
        "Proposition~1.2": "命题~1.2",
        "Sections~2 and~6--8": "第~2 节及第~6--8 节",
        "Sections~2--5": "第~2--5 节",
        "Sections~3--5": "第~3--5 节",
        "Sections~6--9": "第~6--9 节",
        "Section~2, Theorem~8": "第~2 节定理~8",
        "Section~3": "第~3 节",
        "Theorems~1 and~2": "定理~1 和~2",
        "Theorems~1.3 and~1.5": "定理~1.3 和~1.5",
        "Theorems~1.4 and~1.5": "定理~1.4 和~1.5",
        "Theorem~10": "定理~10",
        "Theorem~2": "定理~2",
        "Theorem~30": "定理~30",
    }

    def locator(m):
        text = " ".join(m[1].split())
        if text in locators.values():
            return m[0]
        if text not in locators:
            raise ValueError("Unknown correspondence coloring locator")
        return r"\cite[" + locators[text] + "]"
    return re.sub(r"\\cite\[([^]]+)\]", locator, s)


def correspondence_paper(name, src, tr):
    if name == "references.tex":
        left, right = paragraphs(src), paragraphs(tr)
        if len(left) != len(right):
            raise ValueError("Correspondence bibliography size differs")
        for a, b in zip(left, right):
            if not a.startswith(r"\bibitem"):
                continue
            old, sep, title = b.partition("译名《")
            if (not sep or old.strip() != a.strip() or not title.rstrip().endswith("》。")
                    or features(title)["inline"] != features(a)["inline"]):
                raise ValueError("Correspondence bibliography or Chinese title formula differs")
        return src
    if name == "preamble.tex":
        def macros(t):
            return [line.strip() for line in t.splitlines() if line.startswith((
                r"\newcommand", r"\DeclareMathOperator", r"\numberwithin"))]
        if macros(src) != macros(tr):
            raise ValueError("Coloring preamble conventions differ")
        return src
    a = thin_tree_paper(name, src, tr, correspondence_words)
    if name == "main.tex":
        return a
    for pat in (r"\\(?:ref|eqref)\{[^{}]*\}", r"\\(?:substack|emph|mathbf|KL|TV|EE|PP|1)\b",
                r"\\(?:mathrm|operatorname|mathbb|mathcal)\{[^{}]*\}"):
        if re.findall(pat, a) != re.findall(pat, tr):
            raise ValueError("Correspondence coloring operators or references differ")
    return a


def halving_words(s):
    """0332. Keep the order of the angular conditions, token fluxes and rank labels."""
    for a, b in (
        (r"\text{token exits from }B", r"\text{离开 }B\text{ 的筹码数}"),
        (r"\text{token entries into }B", r"\text{进入 }B\text{ 的筹码数}"),
        (r"\text{strip of half-width }r", r"\text{半宽为 }r\text{ 的条带}"),
        (r"\text{ is a differentiability point of }F", r"\text{ 是 }F\text{ 的可微点}"),
        (r"\text{for }", r"\text{对 }"),
        (r"\text{for every Borel }", r"\text{对每个 Borel 集 }"),
        (r"\text{for some disjoint }", r"\text{存在不相交的 }"),
        (r"\text{if $C\subset K$ lies strictly before $t$}", r"\text{若 $C\subset K$ 严格位于 $t$ 之前}"),
        (r"\text{if $C\subset K$ lies strictly after $t$}", r"\text{若 $C\subset K$ 严格位于 $t$ 之后}"),
        (r"\text{ are pairwise disjoint compact angular intervals.}", r"\text{ 是两两不交的紧角区间。}"),
        (r"\hbox{is a homeomorphism}", r"\hbox{是同胚}"),
        (r"\hbox{the metric}", r"\hbox{上的度量}"),
        (r"\hbox{locally uniformly in }s", r"\hbox{关于 }s\hbox{ 局部一致}"),
        (r"\textbullet\ Initial pair ", r"\textbullet\ 初始点对 "),
        (r"\circ$\ Points obtained by intersections", r"\circ$\ 作交点得到的点"),
        (r"Active, initially\\marked\\absent at $i_-$", r"活跃，起初\\有标记\\在 $i_-$ 无标记"),
        (r"Active, initially\\unmarked\\present at $i_+$", r"活跃，起初\\无标记\\在 $i_+$ 有标记"),
        ("Object & Weight of one finite object & Weak limit", "对象 & 单个有限对象的权重 & 弱极限"),
        ("Vertex &", "顶点 &"),
        ("Participating vertex in $J$", "$J$ 中的参与顶点"),
        ("Edge with its batch time", "附有批次时刻的边"),
        ("Crossing between $I$ and $J$", "$I$ 与 $J$ 之间的交叉点"),
        ("$ on $Z$", "$ 定义在 $Z$ 上"), ("$ on $Z\\times[0,1]$", "$ 定义在 $Z\\times[0,1]$ 上"),
    ):
        s = s.replace(a, b)
    locators = {
        "Appendix~B, Corollary~B.4": "附录~B 的推论~B.4",
        "Chapter~1, Section~3": "第~1 章第~3 节",
        "Chapter~2, Theorem~1.4": "第~2 章定理~1.4",
        "Example~2 and Theorem~3": "例~2 和定理~3",
        "Lemmas~2.1--2.2": "引理~2.1--2.2",
        "Lemma~2.11": "引理~2.11",
        "Lemma~3.2 and the following reduction, pp.~10--11": "引理~3.2 及随后的归约，第~10--11 页",
        "Section~1, p.~2": "第~1 节，第~2 页",
        "Theorem~1(f)": "定理~1(f)",
    }

    def locator(m):
        a = " ".join(m[1].split())
        if a in locators.values():
            return m[0]
        if a not in locators:
            raise ValueError("Unknown halving line locator")
        return r"\cite[" + locators[a] + "]"
    return re.sub(r"\\cite\[([^]]+)\]", locator, s)


def halving_paper(name, src, tr):
    a = thin_tree_paper(name, src, tr, halving_words)
    if name == "main.tex":
        # The preamble contains layout hooks for paragraphs and sections.
        return a
    for pat in (r"\\(?:ref|eqref)\{[^{}]*\}", r"\\(?:texorpdfstring|paragraph|item|emph)\b",
                r"\\(?:operatorname|mathbb|mathcal)\{[^{}]*\}", r"\\(?:searrow|downarrow|liminf|triangle)\b"):
        if re.findall(pat, a) != re.findall(pat, tr):
            raise ValueError("Halving line operators or references differ")

    def table(s):
        return [tokens(t) for t in re.findall(r"\\begin\{tabular\}.*?\\end\{tabular\}", s, re.S)]
    if table(a) != table(tr):
        raise ValueError("Rank labels, normalization or measures differ")
    return a


def squarediff_words(s):
    """0331. Translate square predicates, proof diagram, table and locators."""
    s = s.replace(r"{\rm square\text{-}difference\text{-}free}", r"\text{为无平方差集}")
    s = s.replace(r"\mathrm{squarefree}", r"\text{无平方因子}").replace(
        r"\hbox{and}", r"\hbox{和}")
    s = s.replace(r"{\rm prime}", r"\text{为素数}").replace(r"{\rm on}", r"\text{在}")
    for e, c in (
        (" in block ", "，所在块为 "), (" is good", " 是良好指派"),
        (" is square-difference-free", " 是无平方差集"), (" odd", " 为奇数"),
        (" odd prime", " 为奇素数"), (" on ", " 在 "), (" on the minor arcs", " 在小弧上"),
        (" precedes ", " 先于 "), (" square-difference-free", " 是无平方差集"),
        (" squarefree", " 无平方因子"), ("for all ", "对所有 "), ("for every ", "对每个 "),
        ("is a strict square class modulo ", "为严格平方剩余类，模数为 "),
        ("otherwise", "其他情形"), (" lists, each of length ", " 个列表，每个长 "),
        ("one list of length ", "一个列表，长 "), (" uniform in ", " 均匀取自 "),
        ("restrict to ", "限制为 "), ("all ", "所有 "), (" select their own sublist", " 均选取自己的子列表"),
    ):
        s = s.replace(r"\text{" + e + "}", r"\text{" + c + "}")
    def translate(t):
        for e, c in (
            ("Graph mixing", "图的混合性"), ("Tuple laws", "元组分布"),
            (r"Signed seminorm and\\conductor decay", r"带符号半范数与\\导子衰减"),
            ("Uniform lift moments", "提升的一致矩估计"), ("Actual-square kernel", "实际平方数核"),
            ("Square-step comparison", "平方步长比较"),
            ("Ordered-interval cancellation", "有序区间上的相消"),
            (r"Exceptional-measure expansion,\\weighted recurrence and induction",
             r"例外测度的展开、\\加权递推与归纳"),
            ("text width=", "minimum width="),
        ):
            t = t.replace(e, c)
        return re.sub(r"Section~(\\ref\{[^}]+\})", r"第~\1 节", t)
    s = TIKZ.sub(lambda m: translate(m[0]), s)
    places = {
        "Lemma~3.6 and the proof of Theorem~3.7": "引理~3.6 与定理~3.7 的证明",
        "Lemma~6.2": "引理~6.2",
        "Section~4 of the arXiv version": "arXiv 版第~4 节",
        "Theorems~1 and~2": "定理~1 和~2",
        "Theorems~1.2 and~1.3": "定理~1.2 和~1.3",
        "Theorem~2 of the arXiv version": "arXiv 版定理~2",
        "Theorem~2.8 of the arXiv version": "arXiv 版定理~2.8",
    }
    places.update({"Section~"+v: "第~"+v+" 节" for v in ("1.1", "3", "4", "5")})
    places.update({"Theorem~"+v: "定理~"+v for v in ("1", "1.1", "1.2", "2.2", "3", "4.1")})

    def locator(m):
        key = " ".join(m[1].split())
        if key not in places:
            raise ValueError("Unknown square differences citation locator")
        return r"\cite[" + places[key] + "]"
    return re.sub(r"\\cite\[([^]]+)\]", locator, s)


def squarediff_paper(name, src, tr):
    a = thin_tree_paper(name, src, tr, squarediff_words)
    for pat in (r"\\(?:ref|eqref)\{[^{}]*\}", r"\\(?:nmid|notin|otimes|bigotimes)\b",
                r"\\(?:emph|textit)\{", r"\\(?:toprule|midrule|bottomrule)\b"):
        if re.findall(pat, a) != re.findall(pat, tr):
            raise ValueError("Square differences reference, emphasis or condition differs")
    if name == "figures/parameter-roles.tex":
        def rows(source):
            table = source.split(r"\begin{tabular}")[-1].split(r"\end{tabular}")[0]
            return [(row.count("&"), features(row)["inline"], re.findall(r"\\(?:eq)?ref\{[^{}]*\}", row))
                    for row in table.split(r"\\")]
        if rows(a) != rows(tr):
            raise ValueError("Square differences parameter row differs")
    return a


def prime_difference_words(s):
    """0330. Keep unit and derivative conditions, prime ranges and support."""
    for e, c in (
        (" allowed regular", " 为允许的正则自变量"),
        (" and ", " 且 "), (" avoiding at ", " 避差，指标为 "),
        (" for a prime ", "，其中素数为 "), (" for every ", " 对每个 "),
        (" is prime", " 为素数"), (" on ", " 在 "), (" prime", " 为素数"),
        (" squarefree", " 无平方因子"), (" unmarked blocks ", " 个未标记块 "),
        ("and", "且"), ("at all other classes", "对其余各剩余类"),
        ("for every ", "对每个 "), ("for real ", "对实值 "), ("in at least ", "在至少 "),
        ("otherwise", "其他情形"),
        (r"from Proposition~\ref{prop:prime-minor-arcs}", r"取自命题~\ref{prop:prime-minor-arcs}"),
    ):
        s = s.replace(r"\text{" + e + "}", r"\text{" + c + "}")
    def translate(t):
        for e, c in (
            ("Old plus lists whose addresses forget to $u$", "略去一个块后地址为 $u$ 的原有正号列表"),
            ("concatenate", "拼接"), ("sublist ", "子列表 "),
            ("independent uniform entries", " 个相互独立的均匀项"),
            (r"For $v\in V_+$ with $u_S(v)=(u,\sigma_a)$, retain only indices",
             r"对满足 $v\in V_+$ 和 $u_S(v)=(u,\sigma_a)$ 的槽位，只保留下列指标"),
            ("retained at every ", "指标获保留，对所有 "),
            # With a forced row break, keep the width and centering without a paragraph box.
            ("align=center,text width=11.4cm,anchor=north",
             "align=center,minimum width=11.4cm,anchor=north"),
        ):
            t = t.replace(e, c)
        return t
    s = TIKZ.sub(lambda m: translate(m[0]), s)
    places = {
        "Chapter~3": "第~3 章",
        "Proposition~4.1 and Lemmas~4.2--4.3": "命题~4.1 及引理~4.2--4.3",
        "Theorem~2.8 of the arXiv version": "arXiv 版定理~2.8",
        "Lemmas~5.2--5.3": "引理~5.2--5.3",
        "Theorems~1 and~2": "定理~1 和~2",
        "Theorem~1.1 and the following remarks": "定理~1.1 及其后的注记",
        "section ``Multilinear estimates and Fourier lifts''": "“多重线性估计与 Fourier 提升”一节",
    }
    places.update({"Section~"+v: "第~"+v+" 节" for v in ("1.2", "2.1", "3")})
    places.update({"Theorem~"+v: "定理~"+v for v in ("1.1", "4.1")})

    def locator(m):
        key = " ".join(m[1].split())
        if key not in places:
            raise ValueError("Unknown prime differences citation locator")
        return r"\cite[" + places[key] + "]"
    return re.sub(r"\\cite\[([^]]+)\]", locator, s)


def prime_difference_paper(name, src, tr):
    a = thin_tree_paper(name, src, tr, prime_difference_words)
    for pat in (r"\\(?:articleid|ref|eqref)\{[^{}]*\}", r"\\(?:Prb|Lambda)\b'?", r"\\nmid\b"):
        if re.findall(pat, a) != re.findall(pat, tr):
            raise ValueError("Prime differences reference, weight or condition differs")
    return a


def intersective_words(s):
    """0329. Translate predicates, address labels and citation locators only."""
    for e, c in (
        (" on ", " 在 "), (" prime", " 为素数"), (" regular", " 正则"),
        (" squarefree", " 无平方因子"), ("at the other arguments", "在其他自变量处"),
        ("for every ", "对每个 "), ("for every prime ", "对每个素数 "),
        ("for real ", "对实值 "), ("for some ", "对某个 "),
        ("otherwise", "其他情形"), ("over ", "在 "),
    ):
        s = s.replace(r"\text{" + e + "}", r"\text{" + c + "}")
    s = s.replace(r"\mathrm{prime}", r"\text{为素数}").replace(
        r"\mathrm{squarefree}", r"\text{无平方因子}")
    s = s.replace(r"\hbox{and}", r"\hbox{和}").replace(
        r"\hbox{in at least $t+1$ blocks }", r"\hbox{在至少 $t+1$ 个块中 }")
    def translate(t):
        for e, c in (
            (r"old plus lists\\addresses", r"个原有正号列表\\地址"),
            (r"one new list at $u$\\length", r"$u$ 处的一个新列表\\长度"),
            ("bijective relabeling", "双射重标号"), ("no restriction", "不作限制"),
            (r"restrict the index\\to ", r"把指标\\限制为 "),
            ("probability ", "概率 "), ("uniform on ", "均匀取自 "),
        ):
            t = t.replace(e, c)
        return t
    s = TIKZ.sub(lambda m: translate(m[0]), s)
    places = {
        "Lemmas~2.1--2.2 and Section~3": "引理~2.1--2.2 和第~3 节",
        "Proposition~4.1 and Lemmas~4.2--4.3": "命题~4.1 和引理~4.2--4.3",
        "Theorem~2.8 of the arXiv version": "arXiv 版定理~2.8",
        "Lemmas~5.1--5.2": "引理~5.1--5.2",
        "Proposition~9.2 and Theorem~9.3": "命题~9.2 和定理~9.3",
        "Sections~2.4--2.5 and~4 of the revised version": "修订版第~2.4--2.5 节和第~4 节",
        "Sections~7--8, especially Propositions~7.2 and~8.1": "第~7--8 节，特别是命题~7.2 和~8.1",
        "Section~6, especially Proposition~6.1": "第~6 节，特别是命题~6.1",
    }
    places.update({"Section~"+v: "第~"+v+" 节" for v in ("2", "3", "8")})
    places.update({"Theorem~"+v: "定理~"+v for v in ("1.1", "4.1")})

    def locator(m):
        key = " ".join(m[1].split())
        if key not in places:
            raise ValueError("Unknown intersective polynomial citation locator")
        return r"\cite[" + places[key] + "]"
    return re.sub(r"\\cite\[([^]]+)\]", locator, s)


def intersective_paper(name, src, tr):
    """Check each paragraph, the regrouping diagram, indicators and citations."""
    a = thin_tree_paper(name, src, tr, intersective_words)
    for pat in (r"\\hbox\{[^{}]*\}", r"\\(?:articleid|ref|eqref)\{[^{}]*\}"):
        if re.findall(pat, a) != re.findall(pat, tr):
            raise ValueError("Intersective predicate, address or reference differs")
    if name == "main.tex":
        full = (r"\bibliographystyle{alpha}" + "\n" +
                "\\clearpage\n\\phantomsection\n\\addcontentsline{toc}{section}{References}\n" +
                r"\bibliography{references/references}")
        heading = "\\clearpage\n\\phantomsection\n\\addcontentsline{toc}{section}{参考文献}\n"
        if full in src:
            if heading not in tr:
                raise ValueError("Missing intersective bibliography bookmark")
            a = a.replace(full, heading + "\\bibliographystyle{alpha}\n\\bibliography{references}")
    return a


def cycle_edge_words(s):
    """0328. Map the predicate text and preserve every formula and locator."""
    for e, c in (
        ("for every ", "对每个 "), ("number of parts", "部分数"),
        (" is used by ", " 用于匹配 "), (" and ", " 且 "),
        (" has cut expansion at least ", " 的割扩张率至少为 "),
        (" and every ", " 和每个 "), (" even", " 为偶数"), (" odd", " 为奇数"),
        (" is a pair", " 配成一对"),
        ("two prescribed disjoint pairs occur", "两个指定的不交点对同时出现"),
        (" active", " 活跃"), (" in ", " 在 "), ("if ", "若 "),
    ):
        s = s.replace(r"\text{" + e + "}", r"\text{" + c + "}")
    s = s.replace(r"\text{number of demand-end occurrences at }x",
                  r"x\text{ 作为需求端点出现的次数}")
    for e, c in (("a quotient cycle", "商图中的圈"), ("{lift}", "{提升}"),
                 ("original edges and switch paths", "原边与转换路")):
        s = s.replace(e, c)
    places = {
        "Corollary~22": "推论~22", "Lemma~14": "引理~14", "Lemma~25": "引理~25",
        "Lemma~2.3": "引理~2.3", "Lemma~3.1": "引理~3.1", "Lemma~6.3": "引理~6.3",
        "Proposition~8 and Lemma~9": "命题~8 和引理~9",
        "Section~2.2 and Lemma~23": "第~2.2 节和引理~23",
        "Theorems~1.3 and~1.4": "定理~1.3 和~1.4",
    }
    places.update({"Section~"+v: "第~"+v+" 节" for v in ("1.1", "1.2", "3", "4", "5", "6")})
    places.update({"Theorem~"+v: "定理~"+v for v in ("1", "1.10(iii)", "1.3", "1.7", "21", "6")})

    def locator(m):
        key = " ".join(m[1].split())
        if key not in places:
            raise ValueError("Unknown cycle decomposition locator")
        return r"\cite[" + places[key] + "]"
    return re.sub(r"\\cite\[([^]]+)\]", locator, s)


def cycle_edge_paper(name, src, tr):
    """Check the introduction in the driver too, including both corollary claims."""
    a, b = cycle_edge_words(src), tr
    if name == "main.tex":
        def extract(s):
            abstract = s[s.index(r"\begin{abstract}"):s.index(r"\end{abstract}")]
            intro = s[s.index(r"\section{"):s.index(r"\input{sections/preliminaries}")]
            return abstract + "\n\n" + intro
        a, b = extract(a), extract(b)
    thin_tree_paper("cycle_edge", a, b, lambda x: x)
    for pat in (r"\\begin\{enumerate\}\[[^]]+\]", r"\\Cref\{[^}]*\}", r"\\item\b"):
        if [re.findall(pat, x) for x in paragraphs(a)] != [re.findall(pat, x) for x in paragraphs(b)]:
            raise ValueError("Cycle decomposition reference or enumeration differs")
    return cycle_edge_words(src)


def paired_words(s):
    """0327. Keep the edge names head/tail and the subscript act as notation."""
    for a, b in (
        (r"\text{white faces}", r"\text{白面}"),
        (r"\text{nontriangular regions}", r"\text{非三角形区域}"),
        (r"\text{nontriangular faces}", r"\text{非三角形面}"),
        (r"\hbox{is an integer}", r"\hbox{为整数}"),
        (r"{\rm pair}", r"\text{为配对}"),
        ("The two local edge choices", "两种局部选边方式"),
        ("The local spoke detour", "局部改走辐条的路径"),
    ):
        s = s.replace(a, b)
    places = {
        "Corollary~1.13": "推论~1.13", "Corollary~3": "推论~3",
        "Lemma~1": "引理~1", "Lemma~5": "引理~5",
        "Section~1": "第~1 节", "Section~4": "第~4 节",
        "Section~3.2.1, Lemma~1": "第~3.2.1 节引理~1",
        "Theorem~1": "定理~1", "Theorem~2.2": "定理~2.2",
        "Theorem~4.3": "定理~4.3", "Theorem~4.6": "定理~4.6",
        "Theorem~4.16": "定理~4.16",
    }
    def locator(m):
        key = " ".join(m[2].split())
        if key not in places:
            raise ValueError("Unknown paired states citation locator")
        return m[1] + "[" + places[key] + "]"
    return re.sub(r"(\\cite[pt]?)\[([^]]+)\]", locator, s)


def paired_paper(name, src, tr):
    """Check both the caption and the complete abstract and seven sections."""
    a, b = paired_words(src), tr
    if name == "paper.tex":
        def extract(s):
            abstract = s[s.index(r"\begin{abstract}"):s.index(r"\end{abstract}")]
            body = s[s.index(r"\section{"):s.rindex(r"\end{proof}") + len(r"\end{proof}")]
            return abstract + "\n\n" + body
        a, b = extract(a), extract(b)
    thin_tree_paper("paired", a, b, lambda x: x)
    for pat in (r"\\cite[pt]?(?:\[[^]]*\])?\{[^}]+\}", r"\\Needspace\{[^}]+\}"):
        if [re.findall(pat, x) for x in paragraphs(a)] != [re.findall(pat, x) for x in paragraphs(b)]:
            raise ValueError("Paired states citation or spacing differs")
    return paired_words(src)


def circulant_words(s):
    """0326. Preserve the two predicates and the published citation locators."""
    s = s.replace(r"\text{odd}", r"\text{为奇数}")
    s = s.replace(r"\text{for }", r"\text{对于 }")
    places = {
        "pp.~319--323": "第~319--323 页",
        "Corollary~2 to Theorem~6, p.~333, and Theorem~8 with its Corollary, pp.~335--336":
            "第~333 页定理~6 的推论~2 及第~335--336 页定理~8 和它的推论",
        "p.~321, item~(4), and Theorem~5, pp.~328--329":
            "第~321 页第~(4) 项及第~328--329 页定理~5",
        "Lemma~6 through Theorem~8 and its Corollary, pp.~334--336":
            "第~334--336 页引理~6 至定理~8 及其推论",
        "pp.~320--321": "第~320--321 页",
        "Statement~I": "断言~I",
        "p.~337": "第~337 页",
        "author manuscript, proof of Theorem~3.5, p.~10": "作者手稿第~10 页定理~3.5 的证明",
        "p.~395, footnote~2": "第~395 页脚注~2",
        "p.~330": "第~330 页",
        "Theorem~1": "定理~1",
        "Section~1": "第~1 节",
    }
    def locator(m):
        key = " ".join(m[1].split())
        if key not in places:
            raise ValueError("Unknown circulant paper citation locator")
        return r"\cite[" + places[key] + "]"
    return re.sub(r"\\cite\[([^]]+)\]", locator, s)


def circulant_paper(name, a, b):
    """Compare formula order, printed sign examples, and list labels."""
    for pattern in (r"\\texttt\{(?:[^{}]|\{[-+]\})*\}", r"\\begin\{enumerate\}\[[^]]*\]"):
        if re.findall(pattern, a) != re.findall(pattern, b):
            raise ValueError("Barker sequence or list numbering differs")
    if name == "main.tex":
        driver = "\\bibliographystyle{plain}\n\\begingroup\n\\RaggedRight\n\\bibliography{references}"
        if a.count(driver) != 1:
            raise ValueError("Unexpected circulant bibliography loader")
        a = a.replace(driver, "\\begingroup\n\\RaggedRight\n\\bibliographystyle{plain}\n\\bibliography{references}")
    return thin_tree_paper(name, a, b, circulant_words)


def thin_tree_paper(name, src, tr, words=thin_tree_words):
    """0318–0319. Keep the formula and citation order within each paragraph."""
    from limit_cycles import events
    a = source = words(src)
    b = tr
    if name == "main.tex":
        def abstract(s):
            return s[s.index(r"\begin{abstract}"):s.index(r"\end{abstract}")]
        a, b = abstract(a), abstract(b)
    if [tokens(v) for v in TIKZ.findall(a)] != [tokens(v) for v in TIKZ.findall(b)]:
        raise ValueError("Thin tree hierarchy diagram differs")
    left, right = paragraphs(a), paragraphs(b)
    if [events(t) for t in left] != [events(t) for t in right]:
        raise ValueError("Thin tree formula or reference sequence differs")
    for mark in (r"\item", r"\emph{", r"\caption{", r"\section{", r"\subsection{",
                 r"\subsection*{", r"\subsubsection{", r"\Needspace", r"\smallskip",
                 r"\medskip", r"\noindent", r"\textbf{", r"\footnote{", r"\paragraph{"):
        if [t.count(mark) for t in left] != [t.count(mark) for t in right]:
            raise ValueError("Thin tree prose structure differs")
    for pat in (r"\\(?:text|hbox)\{[^{}]*\}", r"\\input\{[^{}]*\}", r"\\cite\[[^]]+\]",
                r"\\(?:begin|end)\{(?:lemma|proposition|theorem|corollary|proof|definition|figure|remark|enumerate)\}"):
        if [re.findall(pat, t) for t in left] != [re.findall(pat, t) for t in right]:
            raise ValueError("Thin tree predicate, environment or input differs")
    return source


def neighborhood_words(s):
    """0317. Only the prose of predicates, locators and diagram nodes changes."""
    for en, zh in (
        (r"\text{ there is a vertex }", r"\text{ 存在顶点 }"),
        (r"\text{ there is }", r"\text{ 存在 }"),
        (r"\text{ with }", r"\text{ 使得 }"),
        (r"\text{for every }", r"\text{对任意 }"),
        (r"\text{and}", r"\text{且}"),
        (r"\text{some }", r"\text{存在 }"),
        (r"\text{ conflicts with some }(i,s)\in\mathcal C",
         r"\text{ 与某个 }(i,s)\in\mathcal C\text{ 冲突}"),
        (r"\text{ is covered by no member of }", r"\text{ 不被 }"),
        (r"\mathcal R'\cup\mathcal C'\}", r"\mathcal R'\cup\mathcal C'\text{ 中的任何成员覆盖}\}"),
        (r"\text{for every conflict }", r"\text{对任意冲突 }"),
        (r"\text{ for some }x\in U", r"\text{ 对某个 }x\in U\text{ 成立}"),
        (r"\text{ and }", r"\text{ 且 }"),
        (r"\text{ for some }p\in X", r"\text{ 对某个 }p\in X\text{ 成立}"),
        (r"\text{ for some }s\in X", r"\text{ 对某个 }s\in X\text{ 成立}"),
        (r"\text{and hence}", r"\text{因而}"),
    ):
        s = s.replace(en, zh)
    for en, zh in (
        ("Conjecture~6.12", "猜想~6.12"), ("Lemma~4", "引理~4"),
        ("Section~3", "第~3 节"), ("Section~4", "第~4 节"),
        ("Section~5, Theorem~1", "第~5 节定理~1"), ("Theorem~4.3", "定理~4.3"),
    ):
        s = s.replace(r"\cite[" + en + "]", r"\cite[" + zh + "]")
    if r"\begin{tikzpicture}" in s:
        s = s.replace("{covers $z$}", "{覆盖 $z$}").replace("{conflict}", "{冲突}")
    return s


def neighborhood_paper(name, src, tr):
    """0317. Keep the formula and citation order within each paragraph."""
    from limit_cycles import events
    a = source = neighborhood_words(src)
    b = tr
    if name == "main.tex":
        def abstract(s):
            return s[s.index(r"\begin{abstract}"):s.index(r"\end{abstract}")]
        a, b = abstract(a), abstract(b)
    if [tokens(v) for v in TIKZ.findall(a)] != [tokens(v) for v in TIKZ.findall(b)]:
        raise ValueError("Second neighborhood pruning diagram differs")
    left, right = paragraphs(a), paragraphs(b)
    if [events(t) for t in left] != [events(t) for t in right]:
        raise ValueError("Second neighborhood formula or reference sequence differs")
    for mark in (r"\item", r"\emph{", r"\caption{", r"\section{", r"\subsection{",
                 r"\medskip", r"\noindent", r"\textbf{", r"\footnote{", r"\paragraph{"):
        if [t.count(mark) for t in left] != [t.count(mark) for t in right]:
            raise ValueError("Second neighborhood prose structure differs")
    for pat in (r"\\text\{[^{}]*\}", r"\\input\{[^{}]*\}", r"\\cite\[[^]]+\]",
                r"\\(?:begin|end)\{(?:lemma|proposition|theorem|corollary|proof|figure|remark|enumerate)\}"):
        if [re.findall(pat, t) for t in left] != [re.findall(pat, t) for t in right]:
            raise ValueError("Second neighborhood predicate, environment or input differs")
    return source


def euclidean_ramsey_words(s):
    """0316. Only the prose of predicates, locators and diagram nodes changes."""
    for en, zh in (
        (r"\text{ for some }u,v\in M", r"\text{ 对某些 }u,v\in M\text{ 成立}"),
        (r"\text{whenever}\quad g^{[i]}=uv^{-1}",
         r"\text{只要}\quad g^{[i]}=uv^{-1}"),
        (r"\text{whenever }x,y\text{ belong to the same }H\text{-orbit}",
         r"\text{只要 }x,y\text{ 属于同一条 }H\text{-轨道}"),
    ):
        s = s.replace(en, zh)
    for en, zh in (
        ("Conjecture~3", "猜想~3"), ("Conjecture~A", "猜想~A"),
        ("Conjecture~C and the following discussion", "猜想~C 及其后的讨论"),
        ("Corollary~2", "推论~2"), ("Lemma~1", "引理~1"),
        ("Lemma~10.97.2, Tag~00MB", "引理~10.97.2，标签~00MB"),
        ("Proposition~4", "命题~4"), ("Sections~2--3", "第~2--3 节"),
        ("Theorem~1", "定理~1"), ("Theorem~13", "定理~13"),
        ("Theorem~13 and Lemma~15", "定理~13 和引理~15"),
        ("Theorem~2.5, Corollary~2.6, and Theorem~1.42", "定理~2.5、推论~2.6 和定理~1.42"),
        ("Theorem~A.3", "定理~A.3"), ("p.~686 and Section~1", "第~686 页和第~1 节"),
        ("proof of Theorem~A.2", "定理~A.2 的证明"),
    ):
        s = s.replace(r"\cite[" + en + "]", r"\cite[" + zh + "]")
    if r"\begin{tikzpicture}" in s:
        for en, zh in (
            ("Fix the number of colors $r$.", "固定颜色数 $r$。"),
            ("Choose a Hales--Jewett length $n$.", "选取 Hales--Jewett 长度 $n$。"),
            ("Prepare one endpoint $w$", "预备同一个端点 $w$，"),
            (r"with paths of weights $1,\frac12,\ldots,\frac1n$.",
             r"相应的路径权重为 $1,\frac12,\ldots,\frac1n$。"),
            ("Color words using $w$.", "用 $w$ 给字染色。"),
            ("A monochromatic line has $t$ variable positions.", "单色直线上有 $t$ 个可变位置。"),
            ("Use the path of weight $1/t$", "使用权重为 $1/t$ 的路径，"),
            ("at each variable position.", "每个可变位置都这样做。"),
            ("Squared-distance factor: $t(1/t)=1$.", "距离平方的倍数为 $t(1/t)=1$。"),
        ):
            s = s.replace(en, zh)
    return s


def euclidean_ramsey_paper(name, src, tr):
    """0316. Keep the formula and citation order within each paragraph."""
    from limit_cycles import events
    a = source = euclidean_ramsey_words(src)
    b = tr
    if name == "main.tex":
        def abstract(s):
            return s[s.index(r"\begin{abstract}"):s.index(r"\end{abstract}")]
        a, b = abstract(a), abstract(b)
    if [tokens(v) for v in TIKZ.findall(a)] != [tokens(v) for v in TIKZ.findall(b)]:
        raise ValueError("Euclidean Ramsey synchronization diagram differs")
    left, right = paragraphs(a), paragraphs(b)
    if [events(t) for t in left] != [events(t) for t in right]:
        raise ValueError("Euclidean Ramsey formula or reference sequence differs")
    for mark in (r"\item", r"\emph{", r"\caption{", r"\section{", r"\subsection{",
                 r"\noindent", r"\textbf{", r"\footnote{", r"\paragraph{"):
        if [t.count(mark) for t in left] != [t.count(mark) for t in right]:
            raise ValueError("Euclidean Ramsey prose structure differs")
    for pat in (r"\\text\{[^{}]*\}", r"\\input\{[^{}]*\}", r"\\cite\[[^]]+\]",
                r"\\(?:begin|end)\{(?:lemma|proposition|theorem|corollary|proof|figure|remark|enumerate)\}"):
        if [re.findall(pat, t) for t in left] != [re.findall(pat, t) for t in right]:
            raise ValueError("Euclidean Ramsey predicate, environment or input differs")
    return source


def hd_words(s):
    """0308. Bind Chinese predicates, citation locators, and diagram annotations."""
    words = {
        " a line": " 为直线", " available": " 可用", " counted": " 被计入",
        " distinct chosen lifts over ": " 遍历以下曲线上方所选的互异提升：",
        " for every ": " 对每个 ", " forced": " 对应强制分支", " in the group": " 属于该组",
        " valid": " 有效", " valid at ": " 在下述点有效：", "always": " 总成立",
        "and": "和", "and, if specified, ": "以及（如有指定时）",
        "discarded pairs": "舍去的点对", "for every affine line ": "对每条仿射直线 ",
        "generic fiber": "泛纤维", "if ": "若 ", "in ": "在 ",
        "in either orientation": "两种取向均成立", "planar-type motions": "平面型运动",
        "for every ": "对每个 ", "in": "取值于", "in Case (a)": "在情形 (a) 中",
        "or": "或", "when ": "当 ",
    }
    def predicate(m):
        return m[1] + words.get(m[2], m[2]) + "}"
    s = re.sub(r"(\\(?:text|hbox)\{)([^{}]+)\}", predicate, s)

    def locator(m):
        t = m[1]
        t = re.sub(r"Sections?[~ ]([\d.\-]+(?:, [\d.]+)*)( and~[\d.\-]+)?",
                   lambda q: "第~" + q[1].replace(", ", "、") +
                   (q[2].replace(" and", " 和") if q[2] else "") + " 节", t)
        for x,y in (("Appendix", "附录"), ("Proposition", "命题"), ("Corollaries", "推论"),
                    ("Corollary", "推论"), ("Theorems", "定理"), ("Theorem", "定理"),
                    ("Lemma", "引理"), ("Definition", "定义"), ("Example", "例"),
                    ("Tags", "标签"), ("Tag", "标签"), (", and ", " 和 "), (", ", "，"),
                    (" and ", " 和"), (" and~", " 和~")):
            t = t.replace(x,y)
        t = t.replace(r"definition of \(\mathcal D_m\)", r"\(\mathcal D_m\) 的定义")
        return r"\cite[" + t + "]"
    s = re.sub(r"\\cite\[([^]]+)\]", locator, s)

    if r"\begin{tikzpicture}" not in s:
        return s
    for x,y in (
            # Leave the motion labels clear of the arrow and the boundary of the hole.
            ("pos=.48,right,xshift=3pt", "pos=.48,right,xshift=11pt"),
            (r"\node[anchor=east] at (3.16,2.29) {$x$}",
             r"\node[anchor=west,inner sep=1pt] at (3.31,2.25) {$x$}"),
            ("text width=6.0cm] at (4.7,2.25)", "text width=6.95cm] at (4.7,2.25)"),
            ("align=center,font=\\small,text width=", "align=center,font=\\small\\linespread{1.05}\\selectfont,text width="),
            ("Carrier dimension", "承载簇的维数"), ("Normalized time", "归一化时间"),
            ("A region with one dyadic hole", "带一个二进孔洞的区域"),
            (r"Choose a dyadic cube $A_0$ containing $x$ at scale $s$.",
             r"在尺度 $s$ 上选取包含 $x$ 的二进立方体 $A_0$。"),
            (r"If the hole meets $A_0$, nesting places it in one child.",
             r"若孔洞与 $A_0$ 相交，则由嵌套性知，孔洞包含在某个子立方体中。"),
            ("Another child $E$ remains in the region and provides volume\n"
             "  comparable to $s^3$ in three dimensions.",
             "另一个子立方体 $E$ 仍在该区域内，在三维情形下它提供了与 $s^3$ 同阶的体积。"),
            (r"Polynomial estimates\\and scale profiles", r"多项式估计\\与尺度剖面"),
            (r"Sections~\ref{poly:section} and~\ref{sec:profiles}",
             r"第~\ref{poly:section}、\ref{sec:profiles} 节"),
            (r"Secant geometry\\and terminal-curve deletion", r"割线几何\\与末端曲线的删除"),
            ("Sparse-cones argument", "稀疏锥论证"),
            ("Common windows: rank and outer endpoint", "公共窗口下的秩与外端点"),
            ("Separated windows: rank and final curve endpoint,", "分离窗口下的秩与最后的曲线端点，"),
            ("using projection depth at actual centers", "用到实际中心处的投影深度"),
            (r"Symmetric direction selection\\with independent evaluations",
             r"对称地选取方向\\使求值线性无关"),
            (r"Equal-distance graph\\and its pair flats", r"等距图\\及其点对仿射子空间"),
            (r"Uniform concentration\\of evaluation flats", r"求值仿射子空间\\的一致集中性"),
            (r"Very rich motions\\in dimension three", r"三维空间中的\\极富运动"),
            ("Applications to the retained pair flats", "对保留下来的点对仿射子空间的应用"),
            (r"Global concentration\\and the Hilbert bound:\\rank lower bound",
             r"整体集中性与\\希尔伯特界给出\\秩的下界"),
            (r"Lemmas~\ref{red:global-concentration} and~\ref{poly:hilbert}",
             r"引理~\ref{red:global-concentration} 和~\ref{poly:hilbert}"),
            (r"Local concentration:\\cap on neighbor flats in a", r"局部集中性给出\\低次真零点集中"),
            ("proper low-degree zero set", "邻接子空间数的上界"),
            (r"One random sample\\with fixed inclusion probability", r"用固定的入样概率\\作一次随机抽样，"),
            ("and a rank contradiction", "由秩导出矛盾"),
            (r"\(d=3\) deletion\\for the local\\isotropic cap",
             r"\(d=3\) 时删边\\以得到局部\\迷向情形的上界"),
            (r"Proposition~\ref", r"命题~\ref"), (r"Lemma~\ref", r"引理~\ref"),
            (r"Appendix~\ref", r"附录~\ref")):
        s = s.replace(x,y)
    return re.sub(r"Section~(\\ref\{[^{}]+\})", r"第~\1 节", s)


def hd_paper(name, src, tr):
    """0308. Match each paragraph, in particular the two nested sections."""
    from limit_cycles import events
    a = source = hd_words(src)
    b = tr
    if name == "paper.tex":
        def abstract(s):
            return s[s.index(r"\begin{abstract}"):s.index(r"\end{abstract}")]
        a,b = abstract(a),abstract(b)
    if [tokens(x) for x in TIKZ.findall(a)] != [tokens(x) for x in TIKZ.findall(b)]:
        raise ValueError("distinct distances diagram differs")
    first, second = paragraphs(a), paragraphs(b)
    if [events(t) for t in first] != [events(t) for t in second]:
        raise ValueError("distinct distances formula or reference sequence differs")
    for mark in (r"\item", r"\emph{", r"\caption{", r"\paragraph{", r"\footnote{",
                 r"\section{", r"\subsection{", r"\noindent", r"\textbf{"):
        if [t.count(mark) for t in first] != [t.count(mark) for t in second]:
            raise ValueError("distinct distances prose structure differs")
    for pat in (r"\\(?:text|hbox)\{[^{}]*\}", r"\\input\{[^{}]*\}", r"\\ref\*\{[^{}]*\}"):
        if [re.findall(pat,t) for t in first] != [re.findall(pat,t) for t in second]:
            raise ValueError("distinct distances qualifier or input differs")
    return source


def wd_words(s):
    """0301. Bind formula predicates, figure text and citation locators to their source."""
    for src,tr in (
            (r"\text{ prime}", r"\text{ 为素数}"),
            (r"\text{in }\T^D", r"\text{在 }\T^D\text{ 中}"),
            (r"\hbox{or}", r"\hbox{或}"),
            (r"\text{for every }", r"\text{对每个 }"),
            (r"\text{ is used by }", r"\text{ 用于 }"),
            (r"\text{ for all }", r"\text{ 对所有 }"),
            (r"\text{if $b$ is even}", r"\text{若 $b$ 为偶数}"),
            (r"\text{if $b$ is odd}", r"\text{若 $b$ 为奇数}"),
            (r"Each half-line contributes a piece\par", r"每条半直线截出一段，\par"),
            (r"of length at most $1$.\par", r"长度至多为 $1$。\par"),
            (r"Sampled points are at least $1$ apart:\par", r"采样点的间距至少为 $1$，\par"),
            ("at most $2$ points per piece.", "故每段至多有 $2$ 个点。")):
        s = s.replace(src,tr)

    def locator(m):
        t = m[1]
        for x,y in (("Proposition", "命题"), ("Theorems", "定理"), ("Theorem", "定理"),
                    ("Equation", "式"), ("Lemma", "引理"), (" and ", " 和")):
            t = t.replace(x,y)
        t = re.sub(r"^Section~(.*)$", r"第~\1 节",t)
        t = re.sub(r"^pp?\.~([-\d]+)", r"第~\1 页",t)
        return r"\cite[" + t.replace(", (2)", "，(2)") + "]"
    return re.sub(r"\\cite\[([^]]+)\]", locator, s)


def wd_paper(name, src, tr):
    """Check ordered expressions, citation locators, headings and diagram labels."""
    from limit_cycles import events
    a = source = wd_words(src)
    b = tr
    if name == "paper.tex":
        def abstract(s):
            return s[s.index(r"\begin{abstract}"):s.index(r"\end{abstract}")]
        a,b = abstract(a),abstract(b)
    if [tokens(x) for x in TIKZ.findall(a)] != [tokens(x) for x in TIKZ.findall(b)]:
        raise ValueError("Van der Waerden diagram differs")
    first, second = paragraphs(a), paragraphs(b)
    if [x.count("sigma-algebra") for x in first] != [x.count(r"\ensuremath{\sigma}-代数") for x in second]:
        raise ValueError("Van der Waerden independence condition differs")
    if [events(t) for t in first] != [events(t) for t in second]:
        raise ValueError("Van der Waerden formula, reference or order differs")
    for mark in (r"\item", r"\emph{", r"\caption{", r"\input{", r"\paragraph{", r"\footnote{"):
        if [t.count(mark) for t in first] != [t.count(mark) for t in second]:
            raise ValueError("Van der Waerden prose structure differs")
    return source


def ap_words(s):
    """0300. Translate the qualifiers in the formulas and the three diagrams."""
    # In prose qualifiers \rm also occurs as a legacy alternative to \text.
    # Translate event descriptions exactly and keep variable names and tags.
    for x,y in (
            (r"\mathrm{no\ bad}", r"\text{无坏标志}"),
            (r"\mathrm{selected\ origins}", r"\text{为选定的起点}"),
            (r"\mathrm{injective}", r"\text{为单射}"),
            (r"\mathrm{omitted}", r"\text{被略去}"),
            (r"\mathrm{nonomitted}", r"\text{未略去}"),
            (r"{\rm blocks}", r"{\text{块}}"),
            (r"{\rm columns}", r"{\text{列}}"),
            (r"\mathrm{column}", r"\text{列}"),
            (r"{\rm chart}", r"{\text{坐标图}}"),
            (r"{\rm good}", r"{\text{良好}}"),
            (r"{\rm cube}", r"{\text{立方体}}"),
            (r"{\rm boundary}", r"{\text{边界}}"),
            (r"{\rm current\ strict}", r"{\text{当前严格约束}}"),
            (r"{\rm no\ bad}", r"{\text{无坏标志}}"),
            (r"{\rm cube\ in}", r"{\text{为立方体，位于}}"),
            (r"{\rm in\ layer}", r"{\text{位于层}}"),
            (r"{\rm in\ the\ slice}", r"{\text{在切片中}}")):
        s = s.replace(x,y)
    s = s.replace(r"\text{active axes in layer }h",r"\text{第 }h\text{ 层中的活跃轴}")
    s = s.replace(r"\text{bad at every }\varpi\mid d",r"\text{对每个 }\varpi\mid d\text{ 都坏}")
    s = s.replace(r"\hbox{over }\Z/M\Z",r"\hbox{在 }\Z/M\Z\hbox{ 上}")
    for x,y in (
            (" fails the rank test", " 未通过秩检验"), (" for every ", " 对每个 "),
            (" for some ", " 对某个 "), (" from below", " 为下界"),
            (" squarefree", " 无平方因子"), (" such that", " 使得"),
            (" warm bounded", " 受暖限额控制"),
            ("all dimension forecasts", "所有维数的预测值"), ("allowed bound", "允许的界"),
            ("ambient cubes", "环境空间中的立方体"), ("and a sufficient ", "以及一个足够大的 "),
            ("complexity", "复杂度"), ("counts, caps, and coefficient masses", "计数、上界及系数总质量"),
            ("dedicated blocks ", "专用块 "), ("discarded pair", "被舍弃的对"),
            ("enormous", "极大"), ("family size", "族的大小"), ("for every ", "对每个 "),
            ("for every coefficient, including ", "对每个系数，包括 "),
            ("for some integer ", "对某个整数 "), ("full rank and exponent", "满秩且幂指数"),
            ("inactive", "非活跃"), ("into", "取值于"), ("moderate", "适中"),
            ("logarithmic complexity and slice cost", "对数复杂度及切片代价"),
            ("otherwise", "其他情形"), ("phase", "相位"),
            ("positive fractions, scores, and errors", "正的比例、得分及误差"),
            ("pre requirements", "预备要求"), ("prescribed approximation errors", "指定的逼近误差"),
            ("prescribed small error", "指定的小误差"), ("quantity", "量"),
            ("retained ", "保留的 "), ("scale", "尺度"), ("score", "得分"),
            ("slice,test", "切片，检验"), ("survival", "留存"),
            ("terminal input mean", "末端输入的均值"),
            ("there exists an allowed slice ", "存在允许的切片 "), ("warm log data", "暖对数数据"),
            ("and", "和"), ("everywhere", "处处成立"), ("is injective", "是单射"),
            ("on the no-bad set", "在无坏事件的集合上"), ("or", "或")):
        for cmd in (r"\text", r"\hbox"):
            s = s.replace(cmd+"{"+x+"}",cmd+"{"+y+"}")
    for x,y in (
            (r"Integer slots", "整数槽位"), (r"Residual coordinates", "余量坐标"),
            (r"Prepare the cell\\", r"预处理单元\\"),
            (r"rank cuts preserve the certificate\\", r"按秩切分，保留证书\\"),
            (r"Descend along constrained paths\\", r"沿受约束路径下降\\"),
            (r"reach terminal boxes\\", r"到达末端盒\\"),
            (r"Apply the absolute increment\\", r"应用绝对增量\\"),
            (r"obtain a quantitative score\\", r"得到定量得分\\"),
            (r"Return through the layers\\", r"逐层返回\\"),
            (r"passive and active replacement\\", r"被动替换与主动替换\\"),
            (r"Extract a triangular cell\\", r"提取三角单元\\"),
            (r"preserve the required losses\\", r"维持所需的损失界\\"),
            (r"Close the budgets and iterate\\", r"封闭各项限额并迭代\\"),
            (r"prove the density bound\\", r"证明密度界\\"),
            (r"Proposition~\ref{ap:major:preparation}};", r"命题~\ref{ap:major:preparation}};"),
            (r"Proposition~\ref{ap:scalar:forward}};", r"命题~\ref{ap:scalar:forward}};"),
            (r"Lemma~\ref{ap:absolute}};", r"引理~\ref{ap:absolute}};"),
            (r"Sections~\ref{ap:ascent} and~\ref{ap:active}};", r"第~\ref{ap:ascent} 节和第~\ref{ap:active} 节};"),
            (r"Proposition~\ref{ap:macro:extraction}};", r"命题~\ref{ap:macro:extraction}};"),
            (r"Section~\ref{ap:iteration}};", r"第~\ref{ap:iteration} 节};"),
            (r"Warm data at $j$\\$p$, dimensions, higher-layer budgets",
             r"第 $j$ 层的暖数据\\ $p$、维数及上层限额"),
            (r"Bound for $Q'_j-Q_j$\\independent of $Q_{\le j}$",
             r"$Q'_j-Q_j$ 的界\\不依赖于 $Q_{\le j}$"),
            (r"Current width $Q_j$\\and forecast preparation losses",
             r"当前宽度 $Q_j$\\及预测的预处理损失"),
            (r"Cold and late budget $U_j$\\models, rank, path and side scales",
             r"冷限额及后期限额 $U_j$\\模型、秩、路径及边长尺度"),
            (r"Warm input at layer $j-1$\\higher data may now include $U_j$",
             r"第 $j-1$ 层的暖输入\\上层数据现可包含 $U_j$")):
        s = s.replace(x,y)

    def locator(m):
        t = m[1]
        for x,y in (("Proposition", "命题"), ("Problem", "问题"), ("Theorem", "定理"),
                    ("Lemma", "引理"), ("Appendix", "附录"), ("Corollary", "推论"), (" and ", " 和")):
            t = t.replace(x,y)
        t = re.sub(r"^Sections?~(.*)$", r"第~\1 节",t)
        return r"\cite[" + t + "]"
    return re.sub(r"\\cite\[([^]]+)\]", locator, s)


def ap_paper(name, src, tr):
    """Check ordered expressions, citation locators, headings, diagram labels and table cells."""
    from limit_cycles import events
    a = source = ap_words(src)
    b = tr
    if name == "main.tex":
        def abstract(s):
            return s[s.index(r"\begin{abstract}"):s.index(r"\end{abstract}")]
        a,b = abstract(a),abstract(b)
    if [tokens(x) for x in TIKZ.findall(a)] != [tokens(x) for x in TIKZ.findall(b)]:
        raise ValueError("Arithmetic progression diagram differs")
    first, second = paragraphs(a), paragraphs(b)
    if [events(t) for t in first] != [events(t) for t in second]:
        raise ValueError("Arithmetic progression formula, reference or order differs")
    for mark in (r"\item", r"\emph{", r"\caption{", r"\input{", r"\paragraph{", r"\footnote{"):
        if [t.count(mark) for t in first] != [t.count(mark) for t in second]:
            raise ValueError("Arithmetic progression prose structure differs")
    for block in re.findall(r"\\begin\{tabular\}\{.*?\\toprule(.*?)\\bottomrule", b, re.S):
        for line in re.split(r"\\\\(?:\[[^]]*\])?", block.strip()):
            for cell in line.split("&"):
                cell = MATH.sub("",cell)
                if re.search(r"\b[A-Za-z]{4,}\s+[a-z]{3,}\b",cell):
                    raise ValueError("Untranslated text in arithmetic progression table")
    return source


def euclidean_words(s):
    """0299. Translate the fixed qualifiers and labels while retaining their mathematical arguments."""
    for x, y in (
        (r"Arbitrary proper\\five-coloring", r"任意的正常\\五染色"),
        (r"Invariant probability\\on proper labelings", r"正常标号上的\\不变概率测度"),
        (r"Continuous\\translation factor", r"连续平移因子"),
        (r"Weak measurable\\five-coloring", r"弱可测五染色"),
        (r"Angular palettes\\of size at most two", r"大小至多为二的\\角调色板"),
        (r"Common exclusion\\continua on a cycle\\of length $3$, $4$, or $5$",
         r"长度为 $3$、$4$ 或 $5$\\的圈上的共同\\排斥连续统"),
        (r"$3$: Moser graph\\$4$: parity obstruction\\$5$: six-step words",
         r"$3$，莫泽图\\$4$，奇偶性障碍\\$5$，六步词"),
        ("{Contradiction};", "{矛盾};"),
        (r"\quad and\quad", r"\quad 且\quad"),
        (r"\text{a proper $k$-coloring of $\R^2$ exists}", r"\text{正常 $k$-染色在 $\R^2$ 上存在}"),
        (r"\text{a weak measurable $k$-coloring of $\R^2$ exists}", r"\text{弱可测 $k$-染色在 $\R^2$ 上存在}"),
        (r"\text{ is wild}", r"\text{ 是野性的}"),
        (r"\text{ is continuous on }", r"\text{ 在 }"),
        (r"\text{ in its usual topology}", r"\text{ 的通常拓扑下连续}"),
        (r"\text{for some }", r"\text{其中存在 }"),
        (r"\text{ with }", r"\text{ 满足 }"),
        (r"\text{for every }", r"\text{对每个 }"),
        (r"\text{, some }", r"\text{，有某个 }"),
        (r"\text{ belongs to }", r"\text{ 属于 }"),
        (r"\text{ for every }", r"\text{ 对每个 }"),
        (r"\text{ for every open arc }", r"\text{ 对每条开弧 }"),
        (r"\text{for almost every }", r"\text{对几乎所有 }"),
        (r"\text{almost everywhere}", r"\text{几乎处处}"),
        (r"\text{almost everywhere on the smaller arc}", r"\text{在较小的弧上几乎处处}"),
        (r"\text{in }L^1\text{ on the smaller arc}", r"\text{在较小的弧上按 }L^1\text{ 收敛}"),
        (r"\text{in }L^1(S\times S)", r"\text{按 }L^1(S\times S)"),
        (r"\text{in }C^1(I)", r"\text{按 }C^1(I)"),
        (r"\text{ in }L", r"\text{ 于 }L"),
        (r"\text{ near }", r"\text{ 接近 }"),
        (r"\text{ contains a cycle}", r"\text{ 含有圈}"),
        (r"\text{ in the four-cycle}", r"\text{ 在四圈中}"),
        (r"\text{there are }", r"\text{存在 }"),
        (r"\text{if both states are different from }", r"\text{若两个状态均不同于 }"),
        ("[pp.~15--19]", "[第~15--19 页]"),
        ("[Section~2.1]", "[第~2.1 节]"),
        ("[Section~1.A]", "[第~1.A 节]"),
        ("[Sections~3--5]", "[第~3--5 节]"),
    ):
        s = s.replace(x, y)
    def locator(m):
        t = m[2]
        for x, y in (("Theorems", "定理"), ("Theorem", "定理"), ("Lemmas", "引理"),
                     ("Lemma", "引理"), ("Propositions", "命题"), ("Proposition", "命题"),
                     ("Remark", "注"), (" and~", " 和~"), (" and ", " 和")):
            t = t.replace(x, y)
        return m[1] + t + "]"
    return re.sub(r"(\\cite[pt]?\[)([^]]+)\]", locator, s)


def euclidean_paper(name, source, translation):
    from limit_cycles import events
    a = source = euclidean_words(source)
    b = translation
    if name == "main.tex":
        def abstract(s):
            return s[s.index(r"\begin{abstract}"):s.index(r"\end{abstract}")]
        a, b = abstract(a), abstract(b)
    for pattern in (TIKZ, re.compile(r"\\begin\{tabular\}.*?\\end\{tabular\}", re.S)):
        def figures(s):
            return ["".join(t.split()) for t in pattern.findall(s)]
        if figures(a) != figures(b):
            raise ValueError("Euclidean plane figure or coordinate table differs")
    first, second = paragraphs(a), paragraphs(b)
    if [events(t) for t in first] != [events(t) for t in second]:
        raise ValueError("Euclidean plane formula, reference or order differs")
    for mark in (r"\item", r"\emph{", r"\caption{", r"\input{", r"\paragraph{", r"\footnote{"):
        if [t.count(mark) for t in first] != [t.count(mark) for t in second]:
            raise ValueError("Euclidean plane prose structure differs")
    return source


def list_coloring_words(s):
    """0298. Compare the translated math qualifications, cited locators and TikZ labels."""
    for x, y in (
        (r"\text{ for every stable set }I", r"\text{ 对每个稳定集 }I"),
        (r"\text{for some }x\in X", r"\text{对某个 }x\in X"),
        (r"\text{for some }v\in T", r"\text{对某个 }v\in T"),
        (r"\text{and hence}", r"\text{从而}"),
        (r"\text{ is }", r"\text{ 是 }"), (r"\text{-connected}", r"\text{-连通的}"),
        ("(a) Original minimizing systems", "(a) 原始的极小化路径系"),
        ("old footprint", "原足迹"), ("new region", "新区域"),
        (r"\(\mathcal Q_1\): two paths per start", r"\(\mathcal Q_1\)，每个起点两条路"),
        ("(b) One label after combination, rerouting, and grouping",
         "(b) 合并、改道和分组后的一个标号"),
        (r"old bag \(B_j\)", r"原来的袋 \(B_j\)"),
        (r"\(C_j\subseteq J\), if \(j\in I\)", r"\(C_j\subseteq J\)，若 \(j\in I\)"),
        ("Statement~(1.3)", "断言~(1.3)"),
        ("Definition~2.4 and Lemmas~2.5--2.6", "定义~2.4 和引理~2.5--2.6"),
        ("Definition~5.7 and Theorem~5.8", "定义~5.7 和定理~5.8"),
    ):
        s = s.replace(x, y)
    names = {"Conjecture": "猜想", "Corollary": "推论", "Definition": "定义",
             "Lemma": "引理", "Theorem": "定理", "Section": "第"}
    def locate(m):
        kind, number = m.groups()
        return r"\cite[" + names[kind] + "~" + number + (" 节" if kind == "Section" else "") + "]"
    return re.sub(r"\\cite\[(Conjecture|Corollary|Definition|Lemma|Theorem|Section)~(\d+(?:\.\d+)*)\]", locate, s)


def list_coloring_paper(name, source, translation):
    from limit_cycles import events
    a = source = list_coloring_words(source)
    b = translation
    if name == "main.tex":
        def abstract(s):
            return s[s.index(r"\begin{abstract}"):s.index(r"\end{abstract}")]
        a, b = abstract(a), abstract(b)
    if TIKZ.search(a) or TIKZ.search(b):
        def geometry(s):
            return ["".join(t.split()) for t in TIKZ.findall(s)]
        if geometry(a) != geometry(b):
            raise ValueError("TikZ diagram geometry or labels differ")
    first, second = paragraphs(a), paragraphs(b)
    if [events(t) for t in first] != [events(t) for t in second]:
        raise ValueError("List coloring math, locator or order differs")
    for mark in (r"\item", r"\emph{", r"\caption{", r"\input{", r"\paragraph{", r"\footnote{"):
        if [t.count(mark) for t in first] != [t.count(mark) for t in second]:
            raise ValueError("List coloring paper prose structure differs")
    return source


def verdiere_words(s):
    """0297. Keep matrix and graph conditions, figure text and reference locators aligned."""
    for en, zh in (
        ("when ", "当 "), (" has the Strong Arnold Property", " 具有强阿诺德性质"),
        (" candidate", " 为候选组"), (" conflict", " 冲突"), (" fails", " 不成立"),
        (" have four cross holes and different colours", " 之间有四条交叉缺边且颜色不同"),
        (" is a hole", " 是缺边"), (" all coincide", " 全都相同"),
        ("as a whole diagonal block", "整个对角块为零"), ("as a whole group block", "整个组块为零"),
        ("asymmetric tolerances", "非对称情形的容差"), ("entrywise", "逐项成立"),
        ("entrywise strictly positive", "各项均严格为正"),
        ("for every two retained units ", "对任意两个保留的单元 "),
        ("group has a negative eigenvalue", "该组有负特征值"), ("if the nonzero ", "若非零的 "),
        ("mixer parameters", "混合器参数"), ("omitted coordinates", "舍去的坐标"),
        ("on every retained pair ", "对每个保留的配对 "), ("on retained pairs", "对保留的配对"),
    ):
        s = s.replace(r"\text{" + en + "}", r"\text{" + zh + "}")
    for en, zh in (
        (r"\text{ is well-signed for }G", r"\text{ 符合 }G\text{ 的符号条件}"),
        (r"\mathrm{failure}", r"\text{失败}"),
        (r"{\rm iid\ channels}", r"{\text{独立同分布的通道}}"),
        (r"\hbox{by}", r"\hbox{替换成}"),
        (r"\hbox{for every retained }", r"\hbox{对保留的每一对 }"),
        (r"\hbox{on all of }\cX", r"\hbox{在整个 }\cX\hbox{ 上}"),
        (r"{edge \(A\)}", r"{边 \(A\)}"), (r"{edge \(B\)}", r"{边 \(B\)}"),
        ("cut edge $xy$", "割边 $xy$"), ("root labels absent at $y$", "$y$ 处缺失的根标号"),
        ("at least $2q$ in total", "总共至少 $2q$ 个"), ("groups at $z$", "$z$ 处的组"),
        ("absent at $x$", "在 $x$ 处不出现"),
        ("First normalization", "第一次归一化"), ("coordinate pairs", "坐标对"),
        ("Pair differences $R$", "配对之差 $R$"), ("pair sums $H$", "配对之和 $H$"),
        ("have small trace", "迹很小"), ("Second normalization", "第二次归一化"),
        ("within candidate groups", "在各候选组内"), ("Exact complements $Q_eL_e$", "精确补空间 $Q_eL_e$"),
        ("$k_e$ extra directions", "$k_e$ 个额外方向"), ("orthogonal to $R_e$", "与 $R_e$ 正交"),
        (r"one common\\tree bag", r"树上的\\同一个袋"),
        (r"small cross Gram\\via $H$", r"由 $H$ 得较小的\\交叉格拉姆矩阵"),
        ("pp.~572--574", "第~572--574 页"), ("p.~35", "第~35 页"),
        (r"\S1.3 and Theorem~2.4", "第~1.3 节和定理~2.4"),
        ("Section~2, equation~(11)", "第~2 节，式~(11)"),
        ("Corollary~1.2", "推论~1.2"),
    ):
        s = s.replace(en, zh)
    return hadwiger_words(s)


def verdiere_paper(name, source, translation):
    from limit_cycles import events
    a = source = verdiere_words(source)
    b = translation
    if name == "main.tex":
        def abstract(s):
            return s[s.index(r"\begin{abstract}"):s.index(r"\end{abstract}")]
        a, b = abstract(a), abstract(b)
    if TIKZ.search(a) or TIKZ.search(b):
        def geometry(s):
            return ["".join(t.split()) for t in TIKZ.findall(s)]
        if geometry(a) != geometry(b):
            raise ValueError("TikZ diagram geometry or labels differ")
    first, second = paragraphs(a), paragraphs(b)
    if [events(t) for t in first] != [events(t) for t in second]:
        raise ValueError("Colin de Verdiere math, locator or order differs")
    for mark in (r"\item", r"\emph{", r"\caption{", r"\input{", r"\paragraph{"):
        if [t.count(mark) for t in first] != [t.count(mark) for t in second]:
            raise ValueError("Colin de Verdiere paper prose structure differs")
    if name == "sections/14-parameters.tex":
        def cells(s):
            for m in re.finditer(r"\\begin\{tabular\}(.+?)\\end\{tabular\}", s, re.S):
                yield [[events(cell) for cell in row.split("&")] for row in m[1].split(r"\\")]
        if list(cells(a)) != list(cells(b)):
            raise ValueError("Parameter table cells differ")
    return source


def hadwiger_words(s):
    """0296. Translate prose embedded in math, locators and the four-hole diagram."""
    for en, zh in (
        ("and", "且"), (" and ", " 和 "), ("whenever ", "只要 "), (" are injective", " 均为单射"),
        ("all those images equal prescribed vectors", "所有这些像都等于指定的向量"),
        ("unequal pairs", "不相等的对"), ("a specified exact-image constraint of rank ", "指定的秩为 "),
        (" modulo the pins", " 的精确像约束（模固定方向）"),
        ("refined event", "细化后的事件"), (" has its prescribed value for all ", " 取指定值，对所有 "),
        (" for every ", " 对每个 "), ("for every ", "对每个 "),
        ("table evaluation of $d$ against $Y_z$", "按表计算 $d$ 与 $Y_z$ 的配对值"),
        ("table evaluation of $d$ against $X_z$", "按表计算 $d$ 与 $X_z$ 的配对值"),
        ("list toward ", "指向 "), (" is an atom of the list toward ", " 是列表中的原子，该列表指向 "),
        (" is an atom toward ", " 是原子，指向 "), (" in opposite units", " 分属两个单元"),
        ("independent leaf pair", "独立叶对"), ("failure", "失败"),
        ("all four bits equal ", "四个比特都等于 "), ("if ", "若 "),
        ("and all nonzero ", "且所有非零的 "), (" coincide", " 都相同"), ("their first bit", "它们的首比特"),
        ("plus", "正"), ("minus", "负"), ("at every synthetic point", "在每个合成点处"),
        ("the specified summary and basis bits", "指定的摘要和基比特"), ("summary", "摘要"),
        ("assignment", "赋值"), ("an orientation-only flag", "仅依赖定向的标志"),
        (r"a unary status indicator at $\ell$", r"位置 $\ell$ 处的一元状态示性函数"),
        ("the specified binary and Gram indicators", "指定的二元示性函数和格拉姆示性函数"),
        ("for every numerical option ", "对每个数值选项 "), ("flag vector", "标志向量"),
        ("-almost everywhere", " 几乎处处"), ("almost surely", "几乎必然"),
        (" is surjective", " 是满射"), (" is feasible at ", " 可行，所取参数为 "),
        ("almost everywhere, for almost every ", "几乎处处成立，对几乎所有的 "),
        ("some relevant ", "某个相关的 "), (" fails its feasible hit bound", " 不满足其可行命中界"),
        ("early tolerances", "前期容差"), ("small linear errors", "较小的线性误差"),
        ("record-cell count", "记录划分块数"), ("tested scalar Gram bits", "被检验的标量格拉姆比特数"),
    ):
        s = s.replace(r"\text{" + en + "}", r"\text{" + zh + "}")
    for en, zh in (
        (r"\text{on }\cX", r"\text{在 }\cX\text{ 上}"),
        (r"\text{on all of }\cX", r"\text{在整个 }\cX\text{ 上}"),
        (r"\text{in }\F", r"\text{在 }\F\text{ 中}"),
        (r"\sum_{\text{指向 }z}", r"\sum_{\text{指向 }z\text{ 的列表}}"),
        (r"\hbox{against}", r"\hbox{与}"),
        (r"\mathrm{iid\ channels}", r"\text{独立同分布的通道}"),
        (r"{unit \(A\)}", r"{单元 \(A\)}"), (r"{unit \(B\)}", r"{单元 \(B\)}"),
        (r"{solid: edges of \(G\) \qquad dashed: holes}", r"{实线表示 \(G\) 的边 \qquad 虚线表示缺边}"),
    ):
        s = s.replace(en, zh)

    def locator(m):
        x = " ".join(m[2].split())
        x = x.replace("Section~2, especially Lemma~2.1", "第~2 节，特别是引理~2.1")
        for a, b in (("Section~2", "第~2 节"), ("Theorems~", "定理~"),
                     ("Theorem~", "定理~"), ("Lemma~", "引理~"),
                     (" and~", "和~"), (" and ", "和"), ("p.~148", "第~148 页")):
            x = x.replace(a, b)
        return m[1] + x + "]"
    return re.sub(r"(\\cite[pt]\[)([^]]+)\]", locator, s)


def hadwiger_paper(name, source, translation):
    from limit_cycles import events
    a = source = hadwiger_words(source)
    b = translation
    if name == "main.tex":
        def abstract(s):
            return s[s.index(r"\begin{abstract}"):s.index(r"\end{abstract}")]
        a, b = abstract(a), abstract(b)
    if name == "sections/01-introduction.tex":
        def geometry(s):
            return ["".join(t.split()) for t in TIKZ.findall(s)]
        if geometry(a) != geometry(b):
            raise ValueError("Four-hole diagram geometry or labels differ")
    first, second = paragraphs(a), paragraphs(b)
    if [events(t) for t in first] != [events(t) for t in second]:
        raise ValueError("Hadwiger math, locator or order differs")
    for mark in (r"\item", r"\emph{", r"\caption{", r"\input{", r"\paragraph{"):
        if [t.count(mark) for t in first] != [t.count(mark) for t in second]:
            raise ValueError("Hadwiger paper prose structure differs")
    if name == "sections/14-parameters.tex":
        def cells(s):
            for m in re.finditer(r"\\begin\{tabular\}(.+?)\\end\{tabular\}", s, re.S):
                yield [[events(cell) for cell in row.split("&")] for row in m[1].split(r"\\")]
        if list(cells(a)) != list(cells(b)):
            raise ValueError("Parameter table cells differ")
    return source


def borsuk_words(s):
    """0295. Retain support conditions, citation locators and figure data."""
    for en, zh in (
        (r"\text{for some }x\in\mathbb P(V)", r"\text{对某个 }x\in\mathbb P(V)\text{ 成立}"),
        (r"I\text{ a facet of }K", r"I\text{ 是 }K\text{ 的极大面}"),
        (r"\text{ for every }", r"\text{ 对每个 }"),
        (r"\text{ on }x^\perp", r"\text{ 在 }x^\perp\text{ 上}"),
        ("(a) A complementary pair", "(a) 一对互补三元组"),
        ("(b) Link at $a$", "(b) $a$ 处的链环"),
        ("(c) Link at $b$", "(c) $b$ 处的链环"),
        ("{present};", "{存在};"), ("{absent};", "{不存在};"),
    ):
        s = s.replace(en, zh)

    def locator(m):
        x = " ".join(m[1].split()).replace("proof of Corollary~1", "推论~1 的证明")
        x = re.sub(r"Section~([\d.]+)", r"第~\1 节", x)
        for a, b in (("Theorem~", "定理~"), ("Lemma~", "引理~"),
                     ("Corollary~", "推论~"), ("Proposition~", "命题~"), (" and ", "和"), (", ", "、")):
            x = x.replace(a, b)
        return r"\cite[" + x + "]"
    return re.sub(r"\\cite\[([^]]+)\]", locator, s)


def borsuk_paper(name, source, translation):
    from limit_cycles import events
    a = source = borsuk_words(source)
    b = translation
    if name == "main.tex":
        def abstract(s):
            return s[s.index(r"\begin{abstract}"):s.index(r"\end{abstract}")]
        a, b = abstract(a), abstract(b)
    if name.startswith("figures/"):
        def geometry(s):
            return ["".join(t.split()) for t in TIKZ.findall(s)]
        if geometry(a) != geometry(b):
            raise ValueError("Borsuk link, block or matching figure differs")
    first, second = paragraphs(a), paragraphs(b)
    if [events(t) for t in first] != [events(t) for t in second]:
        raise ValueError("Borsuk paper math, locator or order differs")
    for mark in (r"\item", r"\emph{", r"\caption{", r"\input{", r"\paragraph{"):
        if [t.count(mark) for t in first] != [t.count(mark) for t in second]:
            raise ValueError("Borsuk paper prose structure differs")
    return source


def tiling_words(s):
    """0294. Keep conditions, seed counts and the two constructions in order."""
    for en, zh in (
        (" and ", " 且 "), (" for every ", " 对每个 "), ("for every ", "对每个 "),
        ("there exist ", "存在 "), (" with ", " 满足 "), ("whenever ", "只要 "),
        ("or", "或"), (" uniform in ", " 均匀分布于 "),
    ):
        s = s.replace(r"\text{" + en + "}", r"\text{" + zh + "}")
    for token in (r"\Fp", r"\Zmod{r_i^2}", r"\Zmod{a_i}", r"\Zmod{b_i}", r"\Zmod{a_{i'}}"):
        s = s.replace(r"\text{in }" + token, r"\text{在 }" + token + r"\text{ 中}")
    s = s.replace(r"\text{on }P_i", r"\text{在 }P_i\text{ 上}")
    s = s.replace("Region & Inactive seeds & Label space & Number of copies",
                  "区域 & 非活动种子 & 标号空间 & 副本数")

    def locator(m):
        x = m[2].replace("proof of Theorem~2", "定理~2 的证明")
        x = re.sub(r"Sections?~([\d.]+(?:--[\d.]+)?)", r"第~\1 节", x)
        for a, b in (("Theorems~", "定理~"), ("Theorem~", "定理~"),
                     ("Lemma~", "引理~"), ("Definition~", "定义~"),
                     ("Corollary~", "推论~"), ("p.~346", "第~346 页"),
                     (", and ", "及"), (", ", "、"), (" and~", "和~"), (" and ", "和")):
            x = x.replace(a, b)
        return m[1] + x + "]"
    s = re.sub(r"(\\cite[pt]\[)([^]]+)\]", locator, s)
    for en, zh in (
        (r"Word arrays\\with nonconstant\\columns", r"各列都不是\\常值列的词数组"),
        (r"Common solution\\in $\Z^2\times V$\\$V$ cyclic", r"公共解\\位于 $\Z^2\times V$\\$V$ 为循环群"),
        (r"One tile $F$\\in $\Z^2\times\Zmod Q$", r"一个铺砌块 $F$\\位于 $\Z^2\times\Zmod Q$"),
        (r"One finite tile $T$\\and its thickening", r"有限铺砌块 $T$\\及其加厚集"),
        ("construct a solution, then a tiling", "先构造解，再构造铺砌"),
        ("a fully periodic tiling would give a forbidden vertical period",
         "完全周期铺砌将产生一个不允许出现的竖直周期"),
    ):
        s = s.replace(en, zh)
    return s


def tiling_paper(name, source, translation):
    from limit_cycles import events
    a = source = tiling_words(source)
    b = translation
    if name == "paper.tex":
        def intro(s):
            return s[s.index(r"\begin{abstract}"):s.index(r"\input{sections/01-introduction}")].replace(
                r"\tableofcontents", "").replace(r"\clearpage", "")
        a, b = intro(a), intro(b)
    if name.startswith("figures/"):
        def geometry(s):
            return ["".join(t.split()) for t in TIKZ.findall(s)]
        if geometry(a) != geometry(b):
            raise ValueError("Tiling diagram text or geometry differs")
    first, second = paragraphs(a), paragraphs(b)
    if [events(t) for t in first] != [events(t) for t in second]:
        raise ValueError("Tiling paper math, locator or order differs")
    for mark in (r"\item", r"\emph{", r"\caption{", r"\input{"):
        if [t.count(mark) for t in first] != [t.count(mark) for t in second]:
            raise ValueError("Tiling paper prose structure differs")
    tab = re.compile(r"\\begin\{tabular\}.*?\\end\{tabular\}", re.S)
    if ["".join(t.split()) for t in tab.findall(a)] != ["".join(t.split()) for t in tab.findall(b)]:
        raise ValueError("Tiling seeds table differs")
    return source


def triple_mixing_words(s):
    """0293. Translate role and partition conditions, figure text and table headers."""
    for en, zh in (
        (" and ", " 且 "),
        (" and every rational ", " 及每个有理数 "),
        (" for some available triple ", " 对某个可用三元组 "),
        (" refines ", " 细于 "),
        ("as ", "当 "),
        (r"for $\mu$-almost every ", r"对 $\mu$ 几乎处处的 "),
        ("for almost every ", "对几乎处处的 "),
        ("for every ", "对每个 "),
        ("for one shared input ", "对同一个公共输入 "),
        (r"in a \(B\) role", r"在 \(B\) 角色中"),
        (r"in a \(U\) role", r"在 \(U\) 角色中"),
        ("in either role", "在两类角色中均成立"),
        ("otherwise", "其他情形"),
    ):
        s = s.replace(r"\text{" + en + "}", r"\text{" + zh + "}")
    s = s.replace(r"\text{in }L^2(\mu)", r"\text{在 }L^2(\mu)\text{ 中}")
    s = s.replace(r"\hbox{on }[-1/3,1/3]", r"\hbox{在 }[-1/3,1/3]\hbox{ 上}")
    for en, zh in (("can be replaced by", "可换成"), ("for almost every ", "对几乎处处的 "),
                   ("one lower-rank source", "一个较低级别的源")):
        s = s.replace(r"\hbox{" + en + "}", r"\hbox{" + zh + "}")
    for en, zh in (
        ("charged", "被计入"), ("dyadic", "为二进尺度"),
        ("owned", "的归属对象"), ("by", "为"),
        (r"on\ the\ path", "在路径上"),
        (r"attempt\ root", "为尝试根"), (r"for\ the\ segment", "对应于段"),
        ("current", "为当前组"), ("used", "被使用"), (r"used\ at", "用在深度"),
        (r"minimal\ CURRENT", "为极小当前图分量"),
        ("core", "为核心模式"), ("tops", "各顶单元"),
        (r"at\ that\ length", "为该长度"), (r"in\ the\ full\ hull", "在完整包内"),
    ):
        s = s.replace(r"{\rm " + en + "}", r"{\text{" + zh + "}}")
    for en, zh in (
        ("Section~1.8, item~5", "第~1.8 节第~5 项"),
        ("Sections~2 and~10", "第~2、10 节"),
        ("Sections~3--10", "第~3--10 节"),
        ("Section~7, Side estimate", "第~7 节，侧项估计"),
        ("Section~10, One attempt and its restarts", "第~10 节，一次尝试及其重新开始"),
        ("Section~10, Summing the base expansion", "第~10 节，对基础展开求和"),
    ):
        s = s.replace(r"\cite[" + en + "]", r"\cite[" + zh + "]")
    s = re.sub(r"\\cite\[Section~(\d+[BC]?)\]", r"\\cite[第~\1 节]", s)
    for word, zh in (("Theorem", "定理"), ("Lemma", "引理")):
        s = s.replace(r"\cite[" + word + "~", r"\cite[" + zh + "~")
    if r"\begin{tikzpicture}" in s:
        for en, zh in (
            ("{depth}", "{深度}"), ("{actual uses}", "{实际使用}"),
            ("$4K$ depths", "$4K$ 个深度"), ("freeze $Z", "冻结 $Z"),
            ("common test cell", "公共检验单元"), ("block begins", "块开始"),
            ("block ends", "块结束"), ("support cells", "支集单元"),
            ("observation cells", "观测单元"),
            ("one row on $Q$, assigned to bucket $b$", "$Q$ 上的一行，分配到桶 $b$"),
            ("{no new hit}", "{无新命中}"), ("{a new hit}", "{有新命中}"),
            (r"chronological\\order", r"时间\\顺序"),
        ):
            s = s.replace(en, zh)
    if r"\begin{tabular}" in s:
        for en, zh in (
            ("Piece & Observation depth", "部分 & 观测深度"),
            (r"Joint augmented\\operator norm", r"联合增广\\算子范数"),
            (r"Residue modulus\\for support depths", r"支集深度\\分剩余类的模数"),
            ("Initial sum $q_0$", "初始和 $q_0$"), ("Lag $q_h$", "滞后项 $q_h$"),
        ):
            s = s.replace(en, zh)
    return s


def triple_mixing(name, source, translation):
    from limit_cycles import events
    if name == "preamble.tex":
        return source  # Shared checks compare macros, theorem names and numbering.
    source = triple_mixing_words(source)
    if name.startswith("figures/"):
        if "".join(source.split()) != "".join(translation.split()):
            raise ValueError("Triple averages diagram text, chronology or geometry differs")
    if name == "main.tex":
        def abstract(s):
            return s[s.index(r"\begin{abstract}"):s.index(r"\end{abstract}")]
        a, b = abstract(source), abstract(translation)
    else:
        a, b = source, translation
    first, second = paragraphs(a), paragraphs(b)
    if [events(t) for t in first] != [events(t) for t in second]:
        raise ValueError("Triple averages math, citation locator or order differs")
    tables = re.compile(r"\\begin\{tabular\}.*?\\end\{tabular\}", re.S)
    if ["".join(t.split()) for t in tables.findall(a)] != ["".join(t.split()) for t in tables.findall(b)]:
        raise ValueError("Rows table heading or data differs")
    for mark in (r"\paragraph{", r"\item", r"\emph{", r"\caption{", r"\input{"):
        if [t.count(mark) for t in first] != [t.count(mark) for t in second]:
            raise ValueError("Triple averages prose structure differs")
    heq = re.compile(r"\\Heq\{([^}]+)\}")
    if [heq.findall(t) for t in first] != [heq.findall(t) for t in second]:
        raise ValueError("Reference to equation of paper H differs")
    return source


def distinct_slopes_words(s):
    """0292. Preserve locator numbers, modal qualifications and counting roles."""
    for en, zh in (
        ("as ", "当 "),
        ("for almost every ", "对几乎处处的 "),
        ("almost everywhere on ", "几乎处处成立于 "),
        ("otherwise", "其他情形"),
        ("satisfy", "满足"),
        ("for every rational ", "对每个有理数 "),
        (" a product of ", " 是 "),
        (" helper averages", " 个辅助平均的乘积"),
        ("relevant to", "相关于"),
        (" of controlled height", " 的高度受控"),
        ("matched", "匹配"),
        ("for some ", "存在 "),
        ("for some", "对某个"),
        (" on the grid", " 在网格上"),
        ("for core roles", "对核心角色"),
        ("for a side", "对侧项"),
        (" in the base segment", " 在基础段中"),
        (" in the subtree", " 在子树中"),
        (" a summation cell", " 是求和单元"),
    ):
        s = s.replace(r"\text{" + en + "}", r"\text{" + zh + "}")
    s = s.replace(r"\hbox{or}", r"\hbox{或}")

    s = s.replace(r"\text{on }E", r"\text{在 }E\text{ 上}")
    s = s.replace(r"\text{in }L^2(\mu)", r"\text{在 }L^2(\mu)\text{ 中}")
    s = s.replace(r"\text{ an attempt root below }R_0", r"\text{ 是 }R_0\text{ 下方的尝试根}")

    # Translate summation conditions, retaining all symbolic subscripts.
    for en, zh in (
        (r"{\rm current}", r"{\text{为当前组}}"),
        (r"{\rm used}", r"{\text{被使用}}"),
        (r"{\rm in\ the\ retained\ hull}", r"{\text{ 属于保留包}}"),
        (r"{\rm selected}", r"{\text{被选中}}"),
        (r"{\rm core}", r"{\text{为核心模式}}"),
    ):
        s = s.replace(en, zh)

    def locator(m):
        t = m[1].replace("Section~8, subsection on fixing offsets", "第~8 节中关于固定偏移量的小节")
        t = re.sub(r"Sections?~([\d.]+(?:--[\d.]+)?)", r"第~\1 节", t)
        for a, b in (("Lemmas~", "引理~"), ("Lemma~", "引理~"), ("Theorem~", "定理~"),
                     ("Proposition~", "命题~"), ("Corollary~", "推论~"),
                     ("Definition~", "定义~"), ("p.~340", "第~340 页"), (", especially ", "，特别是"),
                     (", and ", " 及"), (", ", "、"), (" and ", " 和")):
            t = t.replace(a, b)
        return r"\cite[" + t + "]"

    return re.sub(r"\\cite\[([^\]]+)\]", locator, s)


def distinct_slopes(name, source, translation):
    from limit_cycles import events
    source = distinct_slopes_words(source)
    if name == "main.tex":
        def abstract(s):
            return s[s.index(r"\begin{abstract}"):s.index(r"\end{abstract}")]
        a, b = abstract(source), abstract(translation)
    elif name == "references.tex":
        for x, y in zip(paragraphs(source), paragraphs(translation)):
            if BIB.search(x):
                titles = TITLE.findall(y)
                if len(titles) != 1 or features(titles[0])["inline"] != features(x)["inline"]:
                    raise ValueError("Distinct slopes bibliography title math differs")
        return source
    else:
        a, b = source, translation
    first, second = paragraphs(a), paragraphs(b)
    if [events(t) for t in first] != [events(t) for t in second]:
        raise ValueError("Distinct slopes math, citation locator or order differs")
    for mark in (r"\paragraph{", r"\item", r"\emph{", r"\caption{", r"\input{"):
        if [t.count(mark) for t in first] != [t.count(mark) for t in second]:
            raise ValueError("Distinct slopes prose structure differs")
    return source


def fourfold_ergodic_words(s):
    """0291. Keep the conditions, diagram text and citation numbers attached."""
    for en, zh in (
        (r"\text{if}", r"\text{当}"),
        (r"\text{corner}", r"\text{角点}"),
        (r"\text{ uses row }", r"\text{ 用第 }"),
        (r"\text{ off the corner}", r"\text{ 行除角点外的项}"),
        (r"\text{for }", r"\text{对 }"),
        (r"\text{-almost every }", r"\text{ 几乎处处的 }"),
        (r"\text{for almost every }", r"\text{对几乎处处的 }"),
        (r"\text{whenever every }", r"\text{当所有 }"),
        (r"\text{ lies in }", r"\text{ 都属于 }"),
        (r"\text{ in increasing role order}", r"\text{ 按角色递增的顺序排列}"),
        (r"\text{ for all }", r"\text{ 对所有 }"),
        (r"\cite[Lemma~6.1 and Proposition~7.3]", r"\cite[引理~6.1 和命题~7.3]"),
        (r"\cite[Part~I, Section~7]", r"\cite[第~I 部分，第~7 节]"),
        (r"\cite[Proposition~2.2]", r"\cite[命题~2.2]"),
        (r"\cite[Section~1, Equation~(1.2)]", r"\cite[第~1 节，式~(1.2)]"),
        (r"\cite[Theorems~1.1 and~1.2]", r"\cite[定理~1.1 和~1.2]"),
        (r"\cite[Theorem~3.11 and Lemma~3.12]", r"\cite[定理~3.11 和引理~3.12]"),
    ):
        s = s.replace(en, zh)
    for number in ("1.1", "2.2", "2.5", "4.1", "4.2", "C"):
        s = s.replace(r"\cite[Theorem~" + number + "]", r"\cite[定理~" + number + "]")
    return s


def fourfold_ergodic(name, source, translation):
    from limit_cycles import events
    source = fourfold_ergodic_words(source)
    if name == "sections/06-activation.tex":
        def squares(s):
            return ["".join(x.split()) for x in TIKZ.findall(s)]
        if squares(source) != squares(translation):
            raise ValueError("Fourfold square: geometry, colour or label differs")
    if name == "main.tex":
        def abstract(s):
            return s[s.index(r"\begin{abstract}"):s.index(r"\end{abstract}")]
        a, b = abstract(source), abstract(translation)
    elif name == "references.tex":
        for x, y in zip(paragraphs(source), paragraphs(translation)):
            if BIB.search(x):
                titles = TITLE.findall(y)
                if len(titles) != 1 or features(titles[0])["inline"] != features(x)["inline"]:
                    raise ValueError("Fourfold bibliography title math differs")
        return source
    else:
        a, b = source, translation
    first, second = paragraphs(a), paragraphs(b)
    if [events(t) for t in first] != [events(t) for t in second]:
        raise ValueError("Fourfold math, citation locator or order differs")
    for mark in (r"\paragraph{", r"\item", r"\emph{", r"\caption{", r"\input{"):
        if [t.count(mark) for t in first] != [t.count(mark) for t in second]:
            raise ValueError("Fourfold prose structure differs")
    return source


def pointwise_multiple_words(s):
    """0290. Translate exact math annotations and retain every citation locator."""
    for en, zh in (
        (r"\text{for $\mu$-almost every }", r"\text{对 $\mu$ 几乎处处的 }"),
        (r"\text{as}", r"\text{当}"),
        (r"\text{for arbitrarily large integers }", r"\text{其中可取任意大的整数 }"),
        (r"\text{for every }", r"\text{对每个 }"),
        (r"\text{ in groups }", r"\text{ 所在组属于 }"),
        (r"\text{(an output role)}", r"\text{（输出角色）}"),
        (r"\text{(an input role)}", r"\text{（输入角色）}"),
        (r"\text{in }", r"\text{在空间 }"),
        (r"\text{-almost surely}", r"\text{ 几乎必然}"),
        (r"\text{row parameter}", r"\text{行参数}"),
        (r"\text{row }", r"\text{行 }"),
        (r"\text{column }", r"\text{列 }"),
        (r"\text{ old parameters }", r"\text{ 原参数 }"),
        (r"\cite[Corollary~1.8]", r"\cite[推论~1.8]"),
        (r"\cite[Lemma~2.3]", r"\cite[引理~2.3]"),
        (r"\cite[Lemma~3.9]", r"\cite[引理~3.9]"),
        (r"\cite[Lemma~6.1 and Proposition~7.3]", r"\cite[引理~6.1 和命题~7.3]"),
        (r"\cite[Proposition~2.2]", r"\cite[命题~2.2]"),
        (r"\cite[Proposition~3.5]", r"\cite[命题~3.5]"),
        (r"\cite[Proposition~3.5 and Lemma~3.6]", r"\cite[命题~3.5 和引理~3.6]"),
        (r"\cite[Sections~3--6]", r"\cite[第~3--6 节]"),
        (r"\cite[Sections~5--6]", r"\cite[第~5--6 节]"),
        (r"\cite[Section~1, Equation~(1.2)]", r"\cite[第~1 节，式~(1.2)]"),
        (r"\cite[Section~5]", r"\cite[第~5 节]"),
        (r"\cite[Section~6]", r"\cite[第~6 节]"),
    ):
        s = s.replace(en, zh)
    for number in ("1.1", "2.5(ii)$'$", "3.11", "3.4", "4.1", "4.2", "C"):
        s = s.replace(r"\cite[Theorem~" + number + "]", r"\cite[定理~" + number + "]")
    return s


def pointwise_multiple(name, source, translation):
    from limit_cycles import events
    source = pointwise_multiple_words(source)
    if name == "figures/square.tex":
        def square(s):
            return "".join(s.split(r"\caption{", 1)[0].split())
        if square(source) != square(translation):
            raise ValueError("Ordered array, highlight or row/column parameter differs")
    if name == "main.tex":
        style = r"\bibliographystyle{amsplain}"
        loader = r"\bibliography{references}"
        block = "\n".join((style, r"\begingroup\raggedright", loader, r"\endgroup"))
        if source.count(block) != 1:
            raise ValueError("Multiple averages bibliography driver differs")
        source = source.replace(block, style + "\n" + loader)
        def abstract(s):
            return s[s.index(r"\begin{abstract}"):s.index(r"\end{abstract}")]
        a, b = abstract(source), abstract(translation)
    else:
        a, b = source, translation
    first, second = paragraphs(a), paragraphs(b)
    if [events(t) for t in first] != [events(t) for t in second]:
        raise ValueError("Multiple averages math, citation locator or order differs")
    for mark in (r"\paragraph{", r"\item", r"\emph{", r"\caption{", r"\input{"):
        if [t.count(mark) for t in first] != [t.count(mark) for t in second]:
            raise ValueError("Multiple averages prose structure differs")
    return source


def bernoulli_convolution_words(s):
    """0289. Normalize only annotations, algorithm prose, headings and exact locators."""
    for en, zh in (
        (r"\text{ for }", r"\text{ 对 }"),
        (r"\text{for }", r"\text{对 }"),
        (r"\text{ retained}", r"\text{ 被保留}"),
        (r"\text{ monic}", r"\text{ 首一}"),
        (r"\text{ admissible}", r"\text{ 容许}"),
        (r"\text{in probability}", r"\text{依概率}"),
        (r"\text{in case }", r"\text{在情形 }"),
        (r"\hbox{at all other displayed centers}", r"\hbox{在列出的所有其余中心处}"),
        (r"\hbox{ big}", r"\hbox{ 为大行}"),
        (r"\ {\rm big}", r"\ \text{为大行}"),
        (r"\ {\rm small}", r"\ \text{对应小行}"),
        (r"\cite[Appendix~B]", r"\cite[附录~B]"),
        (r"\cite[Chapter~III, Section~3, Theorem~III, pp.~28--29]",
         r"\cite[第~III 章第~3 节，定理~III，第~28--29 页]"),
        (r"\cite[Lemma~4.5 and Example~4.7]", r"\cite[引理~4.5 和例~4.7]"),
        (r"\cite[Section~1.1, Theorem~1.2]", r"\cite[第~1.1 节，定理~1.2]"),
        (r"\cite[Theorem~1]", r"\cite[定理~1]"),
        (r"\cite[Theorem~11]", r"\cite[定理~11]"),
        (r"\cite[Theorem~3.2 and Lemma~3.3]", r"\cite[定理~3.2 和引理~3.3]"),
        (r"\normalfont Real numerator", r"\normalfont 实部分子"),
        (r"\normalfont Imaginary numerator", r"\normalfont 虚部分子"),
        ("repeat five times:", "重复五次:"),
        ("in increasing order:", "按递增次序:"),
        ("(single)", "（单个）"),
        ("(pair)", "（成对）"),
    ):
        s = s.replace(en, zh)
    return s


def bernoulli_convolution(name, source, translation):
    """0289. Require exact rational centers, both algorithm blocks and the labeled graph."""
    from limit_cycles import events
    source = bernoulli_convolution_words(source)
    if name == "nonpisot.tex":
        if TIKZ.findall(source) != TIKZ.findall(translation):
            raise ValueError("Digit automaton differs")
    if name == "certificate.tex":
        for env in ("verbatim", "tabular"):
            parts = re.compile(r"\\begin\{" + env + r"\}.*?\\end\{" + env + r"\}", re.S)
            if parts.findall(source) != parts.findall(translation):
                raise ValueError("Rational table or recurrence differs")
    if name == "main.tex":
        def body(t):
            return t[t.index(r"\begin{abstract}"):t.index(r"\input{classification}")]
        a, b = body(source), body(translation)
    else:
        a, b = source, translation
    first, second = paragraphs(a), paragraphs(b)
    if [events(t) for t in first] != [events(t) for t in second]:
        raise ValueError("Bernoulli convolution math, citation or order differs")
    for mark in (r"\paragraph{", r"\emph{", r"\texttt{", r"\caption{"):
        if [t.count(mark) for t in first] != [t.count(mark) for t in second]:
            raise ValueError("Bernoulli convolution prose structure differs")
    return source


def positive_volume_words(s):
    """0288. Formula annotations, bibliographic locators and labels in the vector figures."""
    for en, zh in (
        (r"{\rm large}", r"\text{充分大}"),
        (r"\text{ a full product cell}", r"\text{ 为完整乘积胞腔}"),
        (r"\text{weighted data}", r"\text{加权数据}"),
        (r"\text{slow at }x", r"\text{在 }x\text{ 处为慢方向}"),
        (r"\text{map and point}", r"\text{映射与点}"),
        (r"\text{absolute determinant}", r"\text{行列式绝对值}"),
        (r"\text{ for }1\le j\le d'", r"\text{ 对 }1\le j\le d'"),
        (r"\text{ for all }j", r"\text{ 对所有 }j"),
        (r"\hbox{and}", r"\hbox{且}"),
        (r"\cite[Theorem~2]", r"\cite[定理~2]"),
        (r"\cite[\S1]", r"\cite[第~1 节]"),
        (r"\cite[pp.~324--326]", r"\cite[第~324--326 页]"),
        (r"\cite[Proposition~4 and Corollary~2]", r"\cite[命题~4 和推论~2]"),
        (r"\cite[p.~2607]", r"\cite[第~2607 页]"),
        (r"\cite[Theorems~1--2 and Corollary~4]", r"\cite[定理~1--2 和推论~4]"),
        (r"\cite[Theorem~B]", r"\cite[定理~B]"),
        (r"\cite[\S4, pp.~208--209, equations~(6)--(10)]", r"\cite[第~4 节，第~208--209 页，式~(6)--(10)]"),
        (r"\cite[\S I.7]", r"\cite[第~I.7 节]"),
        (r"\cite[Lemma~3.2 and Proposition~4.1]", r"\cite[引理~3.2 和命题~4.1]"),
        (r"\cite[\S4.1 and Proposition~43]", r"\cite[第~4.1 节和命题~43]"),
        (r"\cite[\S\S4.2.3--4.2.4]", r"\cite[第~4.2.3--4.2.4 节]"),
        (r"\cite[Theorems~6.1.4--6.1.6]", r"\cite[定理~6.1.4--6.1.6]"),
        (r"\cite[Theorems~1--3]", r"\cite[定理~1--3]"),
        (r"\cite[Definition~3.3 and Theorem~3.4]", r"\cite[定义~3.3 和定理~3.4]"),
        ("{slow};", "{慢方向};"), ("{fast};", "{快方向};"),
        ("{past list};", "{过去列表};"), ("{future list};", "{未来列表};"),
        ("{each arrow has lag $D=4$};", "{每支箭头的滞后均为 $D=4$};"),
    ):
        s = s.replace(en, zh)
    return s


def positive_volume(name, source, translation):
    """0288. Match ordered mathematics even in captions and preserve the labelled objects."""
    from limit_cycles import events
    source = positive_volume_words(source)
    if name == "preamble.tex":
        for kind, zh in (("lemma", "引理"), ("proposition", "命题"), ("theorem", "定理"),
                         ("table", "表"), ("figure", "图")):
            fmt = r"\Crefname{" + kind + "}{" + zh + "}{" + zh + "}"
            if translation.count(fmt) != 1 or translation.count(r"\Crefname{" + kind + "}") != 1:
                raise ValueError("Positive volume cross-reference kind differs")
        pairs = re.compile(r"^\\DeclarePairedDelimiter.*$", re.M)
        if pairs.findall(source) != pairs.findall(translation):
            raise ValueError("Positive volume delimiter differs")
    if name.startswith("sections/"):
        if TIKZ.findall(source) != TIKZ.findall(translation):
            raise ValueError("Positive volume vector diagram or text differs")
        first, second = paragraphs(source), paragraphs(translation)
        if [events(t) for t in first] != [events(t) for t in second]:
            raise ValueError("Positive volume formula, reference order or locator differs")
        for mark in (r"\item", r"\emph{", r"\paragraph{", r"\caption{", r"\begin{lemma}["):
            if [t.count(mark) for t in first] != [t.count(mark) for t in second]:
                raise ValueError("Positive volume text structure differs")
        for table in re.findall(r"\\toprule(.*?)\\bottomrule", translation, re.S):
            for row in table.split(r"\\"):
                if row.strip() and not all(HAN.search(x) for x in row.split("&")):
                    raise ValueError("Positive volume table cell translation absent")
    return source


def entropy_counter_words(s):
    """0287. Translate just the printed text in seven formula fragments and the clock."""
    for en, zh in (
        (r"\text{if }|t-50|\ge2\text{ in }[0,100]",
         r"\text{若 }|t-50|\ge2\text{（限于 }[0,100]\text{）}"),
        (r"p\text{ nondecreasing on }[0,3L]", r"p\text{ 在 }[0,3L]\text{ 上单调不减}"),
        (r"\text{for all sufficiently large }r", r"\text{对所有充分大的 }r"),
        (r"\text{and}", r"\text{且}"),
        (r"\text{for every }x\in X", r"\text{对每个 }x\in X"),
        (r"\text{on }H_2(M;\R)", r"\text{在 }H_2(M;\R)\text{ 上}"),
        (r"\cite[Conjecture~1]", r"\cite[猜想~1]"),
        (r"\cite[Proposition~2.30 and Lemma~2.49]", r"\cite[命题~2.30 和引理~2.49]"),
        (r"\cite[Sections~2.2--2.3]", r"\cite[第~2.2--2.3 节]"),
        (r"\cite[Section~2]", r"\cite[第~2 节]"),
        (r"\cite[Section~3]", r"\cite[第~3 节]"),
        (r"\cite[Theorem~1]", r"\cite[定理~1]"),
        (r"\cite[Theorem~2.10]", r"\cite[定理~2.10]"),
        (r"\cite[Theorem~A]", r"\cite[定理~A]"),
        (r"{Reset\\", r"{复位\\"),
        (r"{Preparation\\", r"{准备\\"),
        (r"\\add \(U_\ell(t,z)\)", r"\\加上 \(U_\ell(t,z)\)"),
        (r"{Possible delay\\", r"{可能延迟\\"),
        (r"\\speed set by \(z\)", r"\\速率由 \(z\) 决定"),
        (r"{Readout\\", r"{读出\\"),
        (r"\\add aligned terms to \(z^2\)", r"\\给 \(z^2\) 加同向项"),
        (r"\(a(t)=L\) throughout preparation, delay and readout",
         r"准备、延迟和读出期间始终有 \(a(t)=L\)"),
    ):
        s = s.replace(en, zh)
    return s


def entropy_counter(name, source, translation):
    """0287. Check event order, the entire vector drawing and both bibliography links."""
    from limit_cycles import events
    source = entropy_counter_words(source)
    if name == "clock-figure.tex":
        if len(TIKZ.findall(source)) != 1 or TIKZ.findall(source) != TIKZ.findall(translation):
            raise ValueError("Clock diagram, text or timing differs")
    if name == "main.tex":
        tag = "\\phantomsection\n\\addcontentsline{toc}{section}"
        old = tag + "{References}\n"
        if source.count(old) != 1 or translation.count(tag+"{参考文献}") != 1:
            raise ValueError("References bookmark differs")
        source = source.replace(old, "")
        def main(s):
            return s[s.index(r"\begin{abstract}"):s.index(r"\input{construction}")]
        a, b = main(source), main(translation)
    else:
        a, b = source, translation
    first, second = paragraphs(a), paragraphs(b)
    if [events(t) for t in first] != [events(t) for t in second]:
        raise ValueError("Entropy counterexample formula, locator or order differs")
    for mark in (r"\item", r"\paragraph{", r"\input{", r"\caption{", r"\begin{lemma}["):
        if [t.count(mark) for t in first] != [t.count(mark) for t in second]:
            raise ValueError("Entropy counterexample list or caption differs")
    return source


def triangle_ergodicity_words(s):
    """0286. Match each external locator and the parameter fixed in the first limit."""
    for en, zh in (
        (r"\text{ fixed}", r"\text{ 固定}"),
        (r"\cite[Sections~3.2 and~3.5]", r"\cite[第~3.2 节和第~3.5 节]"),
        (r"\cite[Definition~1.3 and Theorem~1.1]", r"\cite[定义~1.3 和定理~1.1]"),
        (r"\cite[Section~3.4]", r"\cite[第~3.4 节]"),
        (r"\cite[Sections~3.2--3.5]", r"\cite[第~3.2--3.5 节]"),
        ("\\cite[Lemma~3.3, Corollary~4.2,\nand Lemma~5.1]",
         r"\cite[引理~3.3、推论~4.2 和引理~5.1]"),
        (r"\cite[Section~2]", r"\cite[第~2 节]"),
        (r"\cite[Definition~3.1]", r"\cite[定义~3.1]"),
        (r"\cite[Definition~1.16]", r"\cite[定义~1.16]"),
        (r"\cite[Theorem~2 and Remark~2.1]", r"\cite[定理~2 和注~2.1]"),
        (r"\cite[Theorem~1.1, equations~(1.3)--(1.5), and Section~7]",
         r"\cite[定理~1.1、式~(1.3)--(1.5) 和第~7 节]"),
        (r"\cite[Theorem~1.6]", r"\cite[定理~1.6]"),
    ):
        s = s.replace(en, zh)
    return s


def triangle_ergodicity(source, translation):
    """0286. Retain the lemma and proposition kinds of the source environments."""
    from limit_cycles import events
    source = triangle_ergodicity_words(source)
    for kind, zh in (("lemma", "引理"), ("proposition", "命题"), ("theorem", "定理")):
        fmt = r"\Crefname{" + kind + "}{" + zh + "}{" + zh + "}"
        if translation.count(fmt) != 1 or translation.count(r"\Crefname{" + kind + "}") != 1:
            raise ValueError("Triangle theorem reference name differs")
    def body(s):
        return s[s.index(r"\section{"):s.rindex(r"\begingroup")]
    first, second = (paragraphs(body(t)) for t in (source, translation))
    if [events(t) for t in first] != [events(t) for t in second]:
        raise ValueError("Triangle ergodicity formula or locator differs")
    for mark in (r"\item", r"\medskip", r"\noindent", r"\emph{", r"\Needspace{", r"\paragraph{"):
        if [t.count(mark) for t in first] != [t.count(mark) for t in second]:
            raise ValueError("Triangle ergodicity paragraph or list differs")
    return source


def weak_mixing_words(s):
    """0285. Qualifiers in the weak limits and precise companion locators."""
    for en, zh in (
        (r"\text{in }", r"\text{成立于 }"),
        (r"\text{hence}", r"\text{从而}"),
        (r"\text{a.e.}", r"\text{几乎处处}"),
        (r"\text{for almost every }", r"\text{对几乎每个 }"),
        (r"\text{for every }", r"\text{对每个 }"),
        (r"\text{ locally in distributions}", r"\text{ 在分布意义下局部成立}"),
        (r"\text{locally in distributions on }", r"\text{在分布意义下局部成立于 }"),
        (r"\cite[Lemma~3.3, Corollary~4.2, and Lemma~5.1]",
         r"\cite[引理~3.3、推论~4.2 和引理~5.1]"),
        (r"\cite[Theorem~4.1 and Corollary~4.2]", r"\cite[定理~4.1 和推论~4.2]"),
        (r"\cite[Theorem~6.1.4]", r"\cite[定理~6.1.4]"),
        (r"\cite[Section~2]", r"\cite[第~2 节]"),
        (r"\cite[Section~3]", r"\cite[第~3 节]"),
        (r"\cite[Sections~2--6]", r"\cite[第~2--6 节]"),
        (r"\cite[Sections~3--4]", r"\cite[第~3--4 节]"),
        (r"\cite[Sections~4--5]", r"\cite[第~4--5 节]"),
        (r"\cite[Sections~3.2--3.5]", r"\cite[第~3.2--3.5 节]"),
    ):
        s = s.replace(en, zh)
    return s


def weak_mixing_sections(name, source, translation):
    """0285. Keep angular indices, spectral phases, limit order and citations."""
    if not name.startswith("sections/"):
        return source
    from limit_cycles import events
    source = weak_mixing_words(source)
    if [events(t) for t in paragraphs(source)] != [events(t) for t in paragraphs(translation)]:
        raise ValueError("Weak mixing formula, reference or environment sequence differs")
    for mark in (r"\paragraph{", r"\emph{", r"\begin{proof}[", r"\begin{lemma}["):
        if [t.count(mark) for t in paragraphs(source)] != [
                t.count(mark) for t in paragraphs(translation)]:
            raise ValueError("Weak mixing heading or emphasis differs")
    return source


def persistence_words(s):
    """0284. Shared affine lemma and the distinct locators of the earlier paper."""
    s = permanence_words(s)
    for en, zh in (
        (r"\text{ active}", r"\text{ 活动}"),
        (r"\text{ active at }", r"\text{ 活动于 }"),
        (r"\cite[Corollary~5.10]", r"\cite[推论~5.10]"),
        (r"\cite[Lemma~4.7]", r"\cite[引理~4.7]"),
        (r"\cite[Proposition~5.3 and Corollaries~5.4--5.5]",
         r"\cite[命题~5.3 和推论~5.4--5.5]"),
        (r"\cite[Proposition~A.3.2(a)]", r"\cite[命题~A.3.2(a)]"),
        (r"\cite[Section~1.1]", r"\cite[第~1.1 节]"),
        (r"\cite[Section~8, final remark, p.~81]", r"\cite[第~8 节末注，第~81 页]"),
        (r"\cite[Theorem~6]", r"\cite[定理~6]"),
        (r"\cite[preprint, Theorem~1]", r"\cite[预印本，定理~1]"),
        (r"\cite[preprint, Theorem~4.1]", r"\cite[预印本，定理~4.1]"),
    ):
        s = s.replace(en, zh)
    return s


def persistence_sections(name, source, translation):
    """0284. Check the dynamics and the closed segments on the interval diagram."""
    if name.startswith(("sections/", "figures/")):
        if source.count(r"\mbox{") != translation.count(r"\mbox{"):
            raise ValueError("Persistence bound grouping differs")
        return uniform_permanence(name, persistence_words(source), translation)
    return source


def uniform_permanence(name, source, translation):
    """0283. Preserve the closed and open intervals, cut orientations and signs."""
    from limit_cycles import events
    if name == "main.tex":
        # Only the bibliography font size is grouped in this driver.
        style = r"\bibliographystyle{amsplain}"
        loader = r"\bibliography{references}"
        block = "\n".join((style, r"\begingroup", r"\small", loader, r"\endgroup"))
        if source.count(block) != 1:
            raise ValueError("Permanence bibliography driver differs")
        return source.replace(block, style + "\n" + loader)
    if not name.startswith(("sections/", "figures/")):
        return source
    source = permanence_words(source)
    if TIKZ.findall(source) != TIKZ.findall(translation):
        raise ValueError("Permanence interval drawing differs")
    if [events(t) for t in paragraphs(source)] != [events(t) for t in paragraphs(translation)]:
        raise ValueError("Permanence formula, reference or environment sequence differs")
    for mark in (r"\emph{", r"\medskip", r"\noindent", r"\subsection{", r"\caption{"):
        if [t.count(mark) for t in paragraphs(source)] != [
                t.count(mark) for t in paragraphs(translation)]:
            raise ValueError("Permanence paragraph or caption differs")
    return source


def entropy_words(s):
    """0282. The ranges, locators, signed slopes and node positions remain literal."""
    for en, zh in (
        (r"\text{ Borel}", r"\text{ 为 Borel 集}"),
        (r"\text{for $\mu$-almost every $x$}", r"\text{对 $\mu$-几乎处处的 $x$ 成立}"),
        (r"\text{cell label}", r"\text{单元标号}"),
        (r"\text{subject to}", r"\text{约束条件为}"),
        (r"c\text{ a new internal cut of }A_i", r"c\text{ 是 }A_i\text{ 内部的新分点}"),
        ("{block index}", "{块指标}"),
        ("{band $i$}", "{尺度带 $i$}"),
        ("{band $h<i$}", "{尺度带 $h<i$}"),
        ("Section~2.2, Lemmas~5, 6, and~10", "第~2.2 节，引理~5、6 和~10"),
        ("Section~2.2, Propositions~20--21, and Lemma~22", "第~2.2 节，命题~20--21 及引理~22"),
        ("Section~2.2, Proposition~2.8", "第~2.2 节，命题~2.8"),
        ("Corollary~1.4 and Theorem~1.8", "推论~1.4 和定理~1.8"),
        ("Proposition~20 and Lemma~22", "命题~20 和引理~22"),
        ("Section~6.4 and Lemma~6.6", "第~6.4 节和引理~6.6"),
        ("Section~6.4, Lemma~6.6", "第~6.4 节，引理~6.6"),
        ("Section~1", "第~1 节"),
        ("Section~2.2", "第~2.2 节"),
        ("Section~4.1", "第~4.1 节"),
        ("footnote~3", "脚注~3"),
    ):
        if en.startswith(("{", "\\", "c\\")):
            s = s.replace(en, zh)
        else:
            s = s.replace(r"\cite[" + en + "]", r"\cite[" + zh + "]")
    for en, zh in (("Theorem", "定理"), ("Proposition", "命题"), ("Lemma", "引理")):
        s = s.replace(r"\cite[" + en + "~", r"\cite[" + zh + "~")
    return s


def entropy_rate(name, source, translation):
    """0282. Keep each entropy window, cut, theorem and citation in source order."""
    from limit_cycles import events
    if name == "main.tex":
        for command in (r"\renewcommand{\P}", r"\numberwithin", r"\DeclareMathOperator"):
            if [s for s in source.splitlines() if s.startswith(command)] != [
                    s for s in translation.splitlines() if s.startswith(command)]:
                raise ValueError("Entropy probability command, operator or numbering differs")
    elif name == "main.bbl":
        # Simon's chapter has no formula in its title. The containing book does.
        # Check the two printed titles, then count both together in TITLE below.
        title = "重叠的柱集——由动力系统定义的 Cantor 集的大小"
        book = r"遍历论与 $\mathbb Z^d$ 作用"
        full = f"译名《{title}》（载《{book}》）。"
        original = r"\newblock In {\em Ergodic Theory and {$\mathbb Z^d$} Actions}"
        if original not in source or translation.count(full) != 1 or not any(
                t.startswith(r"\bibitem{Simon1996}") and original in t and full in t
                for t in paragraphs(translation)):
            raise ValueError("Simon chapter title or host book differs")
        translation = translation.replace(full, f"译名《{title}（载{book}）》。")
    elif name.startswith("sections/"):
        source = entropy_words(source)
        if TIKZ.findall(source) != TIKZ.findall(translation):
            raise ValueError("Entropy window diagram or annotation differs")
        if [events(t) for t in paragraphs(source)] != [events(t) for t in paragraphs(translation)]:
            raise ValueError("Entropy formula, reference or environment sequence differs")
        for mark in (r"\emph{", r"\paragraph{", r"\subsection{", r"\Needspace{", r"\caption{"):
            if [t.count(mark) for t in paragraphs(source)] != [
                    t.count(mark) for t in paragraphs(translation)]:
                raise ValueError("Entropy paragraph, heading or caption differs")
    return source, translation


def billiard_words(s):
    """0281. Translate the annotations without normalizing any math or locators."""
    s = caustic_words(s)
    for en, zh in (
        (r"\text{for all sufficiently large }", r"\text{对所有充分大的 }"),
        (r"\text{for every fixed }", r"\text{对每个固定的 }"),
        (r"\hbox{as an ordinary holomorphic germ at }t=0",
         r"\hbox{作为 }t=0\hbox{ 处的普通全纯函数芽}"),
        (r"\hbox{line angle}", r"\hbox{直线角}"),
        (r"\hbox{constant}", r"\hbox{为常数}"),
        (r"\text{ is in the parameter disk}", r"\text{ 在参数圆盘内}"),
        (r"\text{arc minus chord}", r"\text{弧长减弦长}"),
        (r"\text{if}", r"\text{若}"),
        (r"\text{on the circle}", r"\text{在圆周上}"),
        (r"\text{on those arcs and a collar}", r"\text{在上述弧及一个领形邻域上}"),
        (r"\hbox{on }C_n", r"\hbox{在 }C_n\hbox{ 上}"),
        (r"\hbox{or}", r"\hbox{或}"),
        (r"\hbox{on the nonsteep collars}", r"\hbox{在非陡方向的领形邻域上}"),
        (r"\hbox{and}", r"\hbox{且}"),
        (r"\hbox{on }|\Im T'|<\eta_1", r"\hbox{在 }|\Im T'|<\eta_1"),
        (r"\hbox{ and collars}", r"\hbox{ 及其领形邻域上}"),
        (r"\text{disk-average}", r"\text{圆盘平均}"),
        (r"\hbox{for almost every }", r"\hbox{对几乎所有 }"),
        (r"\text{when }|t|\le r_{x,k}/2", r"\text{当 }|t|\le r_{x,k}/2\text{ 时}"),
        (r"\text{for real }|t|\le c\,d_k/N(k)", r"\text{在实轴上，} |t|\le c\,d_k/N(k)"),
        (r"\text{ real}", r"\text{ 为实数}"),
        (r"\text{fixed tile}", r"\text{固定小块}"),
        (r"\text{in }\nu_n\text{-probability}", r"\text{依 }\nu_n\text{ 概率}"),
        (r"\text{ is convex as a function of }D", r"\text{ 是 }D\text{ 的凸函数}"),
        (r"\text{ or }", r"\text{ 或 }"),
        (r"\hbox{uniformly for }|h|\le P_j^{-1/2}",
         r"\hbox{对 }|h|\le P_j^{-1/2}\hbox{ 一致成立}"),
        (r"\text{ on the row }h_n+\ell_n\Im S", r"\text{ 在高度 }h_n+\ell_n\Im S\text{ 处的值}"),
        (r"\hbox{harmonic}", r"\hbox{为调和函数}"),
        (r"\hbox{down the cone}", r"\hbox{沿锥域向下}"),
        (r"\hbox{for }|T|\le c_\eps D^{\lambda+\eps}",
         r"\hbox{当 }|T|\le c_\eps D^{\lambda+\eps}\hbox{ 时}"),
        (r"\text{ hits some }D_T\text{ before exiting }R",
         r"\text{ 击中某个 }D_T\text{ 的时间早于离开 }R\text{ 的时间}"),
        (r"\text{there}", r"\text{在该处}"),
        (r"\text{on the concentric square }Q^*\text{ of side }9\rho",
         r"\text{在同心正方形 }Q^*\text{ 上，边长为 }9\rho"),
        (r"\text{on }B(c,10\rho)", r"\text{在 }B(c,10\rho)\text{ 上}"),
        (r"\text{on }\gamma_j\cup\sigma_j^-\cup\sigma_j^+",
         r"\text{在 }\gamma_j\cup\sigma_j^-\cup\sigma_j^+\text{ 上}"),
        (r"\text{uniformly on }", r"\text{一致成立于 }"),
        (r"\text{ odd}", r"\text{ 为奇数}"),
        (r"\text{same side}", r"\text{同侧}"),
        (r"\text{opposite side}", r"\text{异侧}"),
        (r"\text{start}", r"\text{起点}"),
        (r"\text{end}", r"\text{终点}"),
        ("[Appendix~A]", "[附录~A]"),
        ("[Chapters~II, IV and V]", "[第~II、IV、V 章]"),
        ("[Chapter~10, Theorem~4, p.~239]", "[第~10 章，定理~4，第~239 页]"),
        ("[Chapter~I, Lemma~1.2]", "[第~I 章，引理~1.2]"),
        ("[Chapter~I, Theorem~5.3]", "[第~I 章，定理~5.3]"),
        ("[Chapter~II, p.~91]", "[第~II 章，第~91 页]"),
        ("[Theorem~3.7, p.~43]", "[定理~3.7，第~43 页]"),
        ("[Theorem~6.1.1]", "[定理~6.1.1]"),
        ("[Theorem~6.2.1]", "[定理~6.2.1]"),
        ("{A full caustic collar}", "{完整的焦散线领形邻域}"),
        ("{Reflection in line coordinates}", "{直线坐标下的反射}"),
        ("{starting slab}", "{起始带}"),
        (r"{steps $\pm t$}", r"{步长 $\pm t$}"),
        ("with a fixed enlarged margin", "留出加宽的固定余量"),
        ("{shape wall}", "{形状带边界}"),
        ("{depth $", "{深度 $"),
        (r"Reaching the row nearer the wall\\requires leaving the disk.",
         r"要到达更靠近边界的水平线，\\必须离开圆盘。"),
        ("{Robust radius $", "{稳健半径 $"),
        ("quadratic-time cost", "二次时间代价"),
        ("{target point}", "{目标点}"),
        ("$ on the connecting paths", "$ 在连接路径上成立"),
        ("$ and the chosen finite collection of far endpoint jets return unchanged.",
         "$ 和选定的有限个远端点喷射均原样返回。"),
    ):
        s = s.replace(en, zh)
    return s


def billiard_rigidity(name, source, translation):
    """0281. Match equations and references within each block and all six TikZ drawings."""
    from limit_cycles import events
    if name == "main.tex":
        for key in (r"\newcommand", r"\DeclareMathOperator", r"\numberwithin", r"\AddToHook"):
            if [s for s in source.splitlines() if s.startswith(key)] != [
                    s for s in translation.splitlines() if s.startswith(key)]:
                raise ValueError("Billiard rigidity macro, hook or counter differs")
        return source
    if not name.startswith(("sections/", "figures/")):
        return source
    source = billiard_words(source)
    if TIKZ.findall(source) != TIKZ.findall(translation):
        raise ValueError("Rigidity drawing or annotation differs")
    if [events(t) for t in paragraphs(source)] != [events(t) for t in paragraphs(translation)]:
        raise ValueError("Rigidity formula, reference or environment sequence differs")
    for mark in (r"\emph{", r"\paragraph{", r"\subsection{", r"\item", r"\Needspace{"):
        if [t.count(mark) for t in paragraphs(source)] != [
                t.count(mark) for t in paragraphs(translation)]:
            raise ValueError("Rigidity paragraph, list or emphasis differs")
    return source


def caustic_words(s):
    """0280. Match the printed hypotheses, citation locators and envelope diagram."""
    for en, zh in (
        (r"\text{for every }", r"\text{对每个 }"),
        (r"\hbox{for every }", r"\hbox{对每个 }"),
        (r"\hbox{satisfies}", r"\hbox{满足}"),
        (r"{analytic invariant line graphs}", r"{有向直线空间中的解析不变图像}"),
        (r"{support\\envelope}", r"{支撑\\包络}"),
        (r"{nested support envelopes}", r"{嵌套的支撑包络线}"),
        ("[Definition~1.1]", "[定义~1.1]"),
        ("[Appendix, Proposition~A.1]", "[附录，命题~A.1]"),
        ("[Lemma~2.2]", "[引理~2.2]"),
        ("[Lemma~2.3 and Proposition~2.4]", "[引理~2.3 和命题~2.4]"),
        ("[Lemma~2.3]", "[引理~2.3]"),
        ("[Proposition~2.4]", "[命题~2.4]"),
        ("[Lemma~3.6]", "[引理~3.6]"),
        ("[Definition~1.1 and Theorem~1.2]", "[定义~1.1 和定理~1.2]"),
        ("[Proposition~3.3]", "[命题~3.3]"),
        ("[Theorem~1.2]", "[定理~1.2]"),
        ("[Lemma~3.5]", "[引理~3.5]"),
        ("[Section~3]", "[第~3 节]"),
        ("[Section~2.7]", "[第~2.7 节]"),
    ):
        s = s.replace(en, zh)
    for domain in (r"\mathcal D_{11}^{1/2}", r"\mathcal D_{11}^{1}", r"Y_{13}",
                   r"\mathcal D_{17}^{0}", r"\mathcal D_{17}^{1/2}", r"\mathcal D_{18}^{1}",
                   r"\mathcal D_{20}^{1}"):
        s = s.replace(r"\hbox{on }" + domain, r"\hbox{在 }" + domain + r"\hbox{ 上}")
    return s


def caustic_collar(name, source, translation):
    """0280. Keep each statement's formulas, calls to the companion and drawing."""
    from limit_cycles import events
    if name == "main.tex":
        for key in (r"\newcommand", r"\numberwithin"):
            if [s for s in source.splitlines() if s.startswith(key)] != [
                    s for s in translation.splitlines() if s.startswith(key)]:
                raise ValueError("Billiard macro or counter differs")
        return source
    if not name.startswith(("sections/", "figures/")):
        return source
    source = caustic_words(source)
    if TIKZ.findall(source) != TIKZ.findall(translation):
        raise ValueError("Support envelope drawing differs")
    if [events(t) for t in paragraphs(source)] != [events(t) for t in paragraphs(translation)]:
        raise ValueError("Billiard formula, reference or environment sequence differs")
    for mark in (r"\emph{", r"\paragraph{", r"\subsection{"):
        if [t.count(mark) for t in paragraphs(source)] != [
                t.count(mark) for t in paragraphs(translation)]:
            raise ValueError("Billiard paragraph or emphasis differs")
    return source


def standard_words(s):
    """0279. Formula annotations, citation locators and labels on all three diagrams."""
    for en, zh in (
        (r"\text{at the initial point}", r"\text{在初始点处}"),
        (r"\text{selected}", r"\text{选取的球}"),
        (r"\text{near }0", r"\text{在 }0\text{ 附近}"),
        (r"\text{ for every sufficiently large }", r"\text{ 对每个充分大的 }"),
        (r"\text{ for all }", r"\text{ 对所有 }"),
        (r"\text{two rays}", r"\text{两条射线}"),
        (r"^{\rm dyadic}", r"^{\text{二的幂}}"),
        (r"\int_{\rm two\ rays}", r"\int_{\text{两条射线}}"),
        (r"\text{for every }", r"\text{对每个 }"),
        (r"\hbox{satisfies}", r"\hbox{满足}"),
        (r"\hbox{at every cosine zero.}", r"\hbox{在余弦函数的每个零点处成立。}"),
        (r"\hbox{uniformly on }[-1,1]", r"\hbox{在 }[-1,1]\hbox{ 上一致成立}"),
        (r"n\text{ a power of }2", r"n\text{ 为 }2\text{ 的幂}"),
        (r"\hbox{on }F", r"\hbox{在 }F\hbox{ 上}"),
        (r"\hbox{vaguely on }\mathcal U", r"\hbox{在 }\mathcal U\hbox{ 上模糊收敛}"),
        ("[Section~2.2]", "[第~2.2 节]"),
        ("[Conjecture~0.4]", "[猜想~0.4]"),
        ("[Theorem~5.1]", "[定理~5.1]"),
        ("[Theorems~3.3--3.4]", "[定理~3.3--3.4]"),
        ("[Section~2.2, Definition~2.10]", "[第~2.2 节，定义~2.10]"),
        ("{left endpoint}", "{左端点}"),
        ("{right endpoint}", "{右端点}"),
        ("{a matched pair: ", "{一对匹配指标，"),
        # Give the two translated labels clearance from the frame and the dashed guide.
        ("[above,leafblue] at (3.18,4.32)", "[above,leafblue,yshift=3pt] at (3.18,4.32)"),
        ("[above,sweeporange] at (5.74,3.25)",
         "[above,sweeporange,xshift=-5pt,yshift=2pt,fill=white,inner sep=1pt] at (5.74,3.25)"),
        ("{forward $Q$-level}", "{正向 $Q$ 等值线}"),
        ("{backward $F$-levels}", "{反向 $F$ 等值线}"),
        ("{No unit ray}", "{没有单位速射线}"),
        ("{One unit ray}", "{一条单位速射线}"),
        ("{Two unit rays}", "{两条单位速射线}"),
        ("{all secants have speed ", "{所有割线的速度 "),
        ("{unit speed}", "{单位速度}"),
        ("{slow half-line}", "{慢速半直线}"),
    ):
        s = s.replace(en, zh)
    return s


def standard_map(name, source, translation):
    """0279. Preserve the sequence within paragraphs and the labelled diagrams."""
    from limit_cycles import events
    if name == "paper.tex":
        for key in (r"\newcommand", r"\DeclareMathOperator", r"\numberwithin"):
            if [s for s in source.splitlines() if s.startswith(key)] != [
                    s for s in translation.splitlines() if s.startswith(key)]:
                raise ValueError("Standard map macro or counter differs")
        return source
    if not name.startswith(("sections/", "figures/")):
        return source
    source = standard_words(source)
    if TIKZ.findall(source) != TIKZ.findall(translation):
        raise ValueError("Standard map diagram or label differs")
    if [events(t) for t in paragraphs(source)] != [events(t) for t in paragraphs(translation)]:
        raise ValueError("Standard map formula, reference or environment sequence differs")
    for mark in (r"\emph{", r"\paragraph{", r"\subsection*{"):
        if [t.count(mark) for t in paragraphs(source)] != [
                t.count(mark) for t in paragraphs(translation)]:
            raise ValueError("Standard map paragraph heading or emphasis differs")
    return source


def mixing_words(s):
    """0278. Translate the locators and the text within the displayed equations."""
    for en, zh in (
        ("Section~1.1", "第~1.1 节"),
        ("Section~1", "第~1 节"),
        ("Sections~1.2 and~3.4, preprint version", "预印本第~1.2 和~3.4 节"),
        ("Theorem~6.8", "定理~6.8"),
        ("Theorem~1.11", "定理~1.11"),
        ("Propositions~3.1 and~3.2, preprint version", "预印本命题~3.1 和~3.2"),
        ("p.~251", "第~251 页"),
        ("Proposition~3.2, preprint version", "预印本命题~3.2"),
        ("preprint version, proof of Theorem~3.11 and Lemma~3.12", "预印本定理~3.11 的证明及引理~3.12"),
        ("Section~2.2, Proposition~17", "第~2.2 节，命题~17"),
        ("Sections~2.3 and~3.2", "第~2.3 和~3.2 节"),
        ("Theorem~I", "定理~I"),
        ("Theorem~1 and its proof", "定理~1 及其证明"),
        ("Theorems~1.4--1.5 and p.~339", "定理~1.4--1.5 及第~339 页"),
        ("Theorem~4.1", "定理~4.1"),
        ("Section~1.7, p.~7", "第~1.7 节，第~7 页"),
        ("Section~9", "第~9 节"),
    ):
        s = s.replace(r"\cite[" + en + "]", r"\cite[" + zh + "]")
    for en, zh in (
        (r"\text{for every }", r"\text{对每个 }"),
        (r"\text{ depends on }O\text{ only through }", r"\text{ 对 }O\text{ 的依赖仅通过 }"),
        (r"\text{for }\nu\text{-almost every }", r"\text{对 }\nu\text{-几乎每个 }"),
        (r"\text{ bounded and measurable}", r"\text{ 有界且可测}"),
        (r"\text{-almost surely}", r"\text{-几乎必然}"),
        (r"\text{for almost every actual pair }", r"\text{对几乎每个实际取到的有序对 }"),
        (r"\text{ finite}", r"\text{ 有限}"),
        (r"\text{the projection onto }\Ker B_{i,u}", r"\text{到 }\Ker B_{i,u}\text{ 上的投影}"),
        (r"\text{for }\pi_i^u\text{-almost every }", r"\text{对 }\pi_i^u\text{-几乎每个 }"),
        (r"\pi\text{-almost every }", r"\pi\text{-几乎每个 }"),
        (r"\text{-almost everywhere}", r"\text{-几乎处处}"),
        (r"\text{ for some defined }", r"\text{ 对某个有定义的 }"),
    ):
        s = s.replace(en, zh)
    return s


def multiple_mixing(name, source, translation):
    """0278. Retain the order of each argument and all operator arrows."""
    from limit_cycles import events
    if name == "figures/operator-square.tex":
        head, sep, tail = source.partition(r"\caption{")
        if (not sep or not translation.startswith(head + sep)
                or not translation.endswith(tail[tail.rindex(r"\label{"):])):
            raise ValueError("Operator square drawing differs")
    elif name.startswith("sections/"):
        source = mixing_words(source)
        if [t.count("sigma-finite") for t in paragraphs(source)] != [
                t.count(r"\ensuremath{\sigma} 有限") for t in paragraphs(translation)]:
            raise ValueError("Mixing sigma-finiteness differs")
    elif name == "preamble.tex":
        for key in (r"\renewcommand{\P}", r"\DeclareMathOperator"):
            if [s for s in source.splitlines() if s.startswith(key)] != [
                    s for s in translation.splitlines() if s.startswith(key)]:
                raise ValueError("Operator or probability notation differs")
        return source
    else:
        return source
    if [events(t) for t in paragraphs(source)] != [events(t) for t in paragraphs(translation)]:
        raise ValueError("Mixing formula, reference or environment sequence differs")
    if [t.count(r"\emph{") for t in paragraphs(source)] != [
            t.count(r"\emph{") for t in paragraphs(translation)]:
        raise ValueError("Mixing emphasis differs")
    return source


def torus_words(s):
    """0277. Keep citation keys and their exact locations, including section and page numbers."""
    for en, zh in (
        (r"\cite[\S 6, p.~76]{Ulam1960}", r"\cite[第~6 节，第~76 页]{Ulam1960}"),
        (r"\cite[\S 4, no.~7, p.~107]{Rokhlin1949}", r"\cite[第~4 节第~7 条，第~107 页]{Rokhlin1949}"),
        (r"\cite[\S 7, p.~13]{Rokhlin1960}", r"\cite[第~7 节，第~13 页]{Rokhlin1960}"),
        (r"\cite[p.~196, Theorem~(a)]", r"\cite[第~196 页，定理~(a)]"),
        (r"\cite[p.~95, equation~(2)]", r"\cite[第~95 页，式~(2)]"),
        (r"\cite[Theorem~", r"\cite[定理~"),
        (r"\hbox{on a neighborhood of the enlarged }K_r", r"\hbox{在扩大的 }K_r\hbox{ 的某个邻域上}"),
        (r"\hbox{for every }", r"\hbox{对每个 }"),
        (r"\hbox{approximates }", r"\hbox{逼近 }"),
        (r"\hbox{in }L^2", r"\hbox{在 }L^2\hbox{ 中}"),
    ):
        s = s.replace(en, zh)
    return s


def three_torus(name, source, translation):
    """0277. Verify the ordered formulas and references for each paragraph."""
    from limit_cycles import events
    if name == "main.bbl":
        for src, zh in zip(paragraphs(source), paragraphs(translation)):
            titles = TITLE.findall(zh)
            if BIB.search(src) and (len(titles) != 1
                                    or features(titles[0])["inline"] != features(src)["inline"]):
                raise ValueError("Three-torus bibliography title math differs")
    elif name.startswith("sections/"):
        source = torus_words(source)
        if [events(t) for t in paragraphs(source)] != [events(t) for t in paragraphs(translation)]:
            raise ValueError("Three-torus formula or reference sequence differs")
        if [t.count(r"\emph{") for t in paragraphs(source)] != [
                t.count(r"\emph{") for t in paragraphs(translation)]:
            raise ValueError("Three-torus emphasis differs")
    return source


def lienard(name, source, translation):
    """0276. Compare formulas, references and environments in reading order."""
    from limit_cycles import events

    if name == "sections/references.tex":
        # Original items and URLs are checked again in the paragraph loop.
        # Check formulas within each translated title before removing the gloss.
        for src, zh in zip(paragraphs(source), paragraphs(translation)):
            titles = TITLE.findall(zh)
            if BIB.search(src) and (len(titles) != 1
                                    or features(titles[0])["inline"] != features(src)["inline"]):
                raise ValueError("Liénard bibliography title math differs")
    elif name.startswith("sections/"):
        source = source.replace(r"\text{for every }", r"\text{对每个 }")
        source = source.replace(r"\hbox{whenever }", r"\hbox{只要 }")
        source = source.replace(r"\hbox{at }", r"\hbox{这里 }")
        source = source.replace(r"\cite[Sections~2.2--2.3]{Perko}",
                                r"\cite[第~2.2--2.3 节]{Perko}")
        if events(source) != events(translation):
            raise ValueError("Liénard formula or reference sequence differs")
        if source.count(r"\emph{") != translation.count(r"\emph{"):
            raise ValueError("Liénard emphasis differs")
    elif name == "figures/half-arcs.tex":
        tikz = re.compile(r"\\begin\{tikzpicture\}.*?\\end\{tikzpicture\}", re.S)
        if (len(tikz.findall(source)) != 1 or tikz.findall(source) != tikz.findall(translation)
                or events(source) != events(translation)):
            raise ValueError("Liénard diagram or caption formula differs")
    return source


def compare(original, translated, *, pending=()):
    errors, files, totals = [], {}, Counter()
    labels, keys, refs, cited, included = [], [], set(), set(), set()
    en = {x.relative_to(original).as_posix() for x in original.rglob("*.tex")}
    # 0242. Compare every bundled PGF runtime file by name and content.
    # Treat the tree as typesetting dependencies only after checking it.
    if (original / "tex/runtime").exists():
        runtime = sorted(x.relative_to(original).as_posix()
                         for x in (original / "tex/runtime").rglob("*") if x.is_file())
        manifest = b"".join(k.encode() + b"\0" + hashlib.sha256(
            (original / k).read_bytes()).digest() for k in runtime)
        if len(runtime) != 55 or hashlib.sha256(manifest).hexdigest() != (
                "231bbd4dcf46a488342ff7c8d536bdacfb5ed71e8b9d97c4802a4efc7210400e"):
            raise ValueError("Unexpected bundled PGF runtime")
        en.difference_update(runtime)
    # Bundled pdfTeX glyph table, compiled for the English PDF only.
    bundled = "vendor/texdeps/texmf/tex/generic/pdftex/glyphtounicode.tex"
    if bundled in en:
        if read(original / bundled)[1] != "d60a4ce13159e674114982753354dae758da06760f7b6be220da8caa3a144ce8":
            raise ValueError("Unexpected pdfTeX glyph table")
        en.remove(bundled)
    # 0162: metadata-only pdfTeX wrapper. Require the entire known
    # driver, including the actual manuscript entry, before excluding it.
    if "tooling-driver.tex" in en:
        if (original / "tooling-driver.tex").read_bytes().rstrip(b"\r\n") != (
                br"\pdftrailerid{}\pdfsuppressptexinfo=15\input{paper.tex}"):
            raise ValueError("Unexpected pdfTeX driver")
        en.remove("tooling-driver.tex")
    zh = {x.relative_to(translated).as_posix() for x in translated.rglob("*.tex")}
    entry = "paper.tex" if "paper.tex" in en else "main.tex"
    if entry not in en:
        raise ValueError("Missing original entry point")
    targets = {x: ("main.tex" if x == entry else x) for x in en}
    # Retain the original bibliography ordering and every printed field.
    # The .bib source has additional metadata not emitted by plain.bst.
    main_source = read(original / entry)[0]
    split_report = report_inputs(original, en) if r"\includepdf[" in main_source else {}
    # 0239 keeps its manual bibliography beside manuscript/. The Chinese
    # source is self-contained. Only this literal input path is remapped.
    sibling_bib = r"\input{../references/references}"
    if sibling_bib in main_source:
        if (original.name != "manuscript" or "references.tex" in en
                or main_source.count(sibling_bib) != 1):
            raise ValueError("Ambiguous sibling bibliography")
        targets["../references/references.tex"] = "references.tex"
    separate_bib = (r"\input{latex/references.tex}" in main_source and
                    "latex/references.tex" in en and
                    read(original / "latex/references.tex")[0].strip() ==
                    "\\bibliographystyle{plain}\n\\bibliography{references}")
    # 0269 loads only the two BibTeX commands through references.tex.
    # Bind that loader to its original bytes and compare the regenerated
    # main.bbl to the bilingual references.tex. Never drop an inline work.
    root_loader = False
    if ({"sections/02-dyadic.tex", "sections/14-cell-correction.tex", "references.tex"} <= en
            and main_source.count(r"\input{references}") == 1
            and r"\bibliography{" not in main_source):
        loader, digest = read(original / "references.tex")
        if loader.strip() == "\\bibliographystyle{plain}\n\\bibliography{references}":
            root_loader = True
            main_source += "\n" + loader
            del targets["references.tex"]
            files["references.tex"] = dict(source_sha256=digest, loader="main.bbl")
    fixed_ramsey = {"figures/validation.tex", "sections/03-learning.tex",
                    "sections/04-marking.tex", "sections/05-compression.tex"} <= en
    if fixed_ramsey:
        if (entry != "main.tex" or main_source.count(r"\input{references.tex}") != 1
                or r"\bibliography{" in main_source or "references.tex" not in en):
            raise ValueError("Unexpected Fixed Ramsey driver")
        loader, digest = read(original / "references.tex")
        main_source += "\n" + fixed_ramsey_loader(loader)
        root_loader = True
        del targets["references.tex"]
        files["references.tex"] = dict(source_sha256=digest, loader="main.bbl")
    if separate_bib:
        main_source += "\n" + read(original / "latex/references.tex")[0]
    bib = re.search(r"\\bibliography\{(references(?:/references|/literature)?|refs(?:/sources)?|bibliography|sources/references)\}", main_source)
    bibtex = bool(bib)
    if bibtex:
        bibfile = bib[1] + ".bib"
        styles = re.findall(r"\\bibliographystyle\{([^}]+)\}", main_source)
        if len(styles) != 1 or (styles[0],bib[1]) not in {
            ("alpha","references"), ("alpha","references/references"), ("plainurl","references"), ("alphaurl","references/references"), ("amsplain","references/references"), ("amsplain","references"), ("abbrv","references"), ("plain","references"), ("plain","refs"), ("plain","references/literature"), ("plain","refs/sources"), ("abbrvnat","references"), ("plainnat","references"), ("plainnat","references/references"), ("plainnat","bibliography"), ("plainnat","sources/references")
        }:
            raise ValueError("Unexpected BibTeX style or bibliography path")
        style = styles[0]
    if bibtex:
        if "references.tex" in en and not root_loader:
            raise ValueError("Unexpected mixture of BibTeX and references.tex")
        data, bibhash = read(original / bibfile)
        dbkeys = re.findall(r"(?im)^@\w+\s*\{\s*([^,}\s]+)\s*,", data)
        if not dbkeys or len(dbkeys) != len(set(dbkeys)):
            errors.append(["references.bib", "empty bibliography or duplicate key"])
        targets[Path(entry).with_suffix(".bbl").name] = "references.tex"
    # For a checkpoint, read future labels and citations from the original.
    # No untranslated section may be present in the translated tree.
    # The command line used for publication never permits pending sections.
    for name in pending:
        # 0300. Only numbered appendix files explicitly included by this driver
        # can be left out of an in-progress copy. Figures and drivers are required.
        appendix = ("foundations/foundations.tex" in en and "sections/00-introduction.tex" in en
                    and re.fullmatch(r"foundations/\d\d-[a-z-]+\.tex",name)
                    and name[:-4] in INPUT.findall(read(original / "foundations/foundations.tex")[0]))
        # 0336 has four manuscript modules directly beside the driver.
        influence_modules = {"introduction.tex", "fourier.tex", "restriction.tex", "completion.tex"}
        influence = (en == influence_modules | {"main.tex", "references.tex"}
                     and name in influence_modules and name[:-4] in INPUT.findall(main_source))
        if name not in en or name in zh or not (name.startswith("sections/") or appendix or influence):
            raise ValueError(f"Invalid pending section {name}")
        src = read(original / name)[0]
        labels.extend(LABEL.findall(src))
        cited.update(key for _, _, group in citations(src) for key in group)
        included.update(k if k.endswith(".tex") else k+".tex" for k in INPUT.findall(src))
        del targets[name]
    if set(targets.values()) != zh:
        raise ValueError(f"TeX inventory mismatch: {sorted(set(targets.values()) ^ zh)}")
    for name, target in sorted(targets.items()):
        a, ah = read(original / name)
        if split_report:
            a = split_report[name]
        if name == entry and sibling_bib in main_source:
            a = a.replace(sibling_bib, r"\input{references}")
        b, bh = read(translated / target)
        if ({"figures/local-pairing.tex", "figures/interpolation.tex", "figures/two-page.tex"}
                <= en and name.endswith(".tex")):
            try:
                a = crossing_paper(name, a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if ({"figures/chord-pairing.tex", "figures/triangular-grid.tex", "sections/detector.tex"}
                <= en and name.endswith(".tex")):
            try:
                a = bipartite_paper(name, a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if ({"sections/03_arithmetic.tex", "sections/08_alignment.tex"} <= en and name in en):
            try:
                a = hindman_paper(name, a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if ({"linecover.tex", "incidence.tex", "figures/two-coordinates.tex"} <= en and name in en):
            try:
                a = cover_paper(name, a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if ({"deletion.tex", "selection.tex", "figures/merge-split.tex"} <= en and name in en):
            try:
                a = ryser_paper(name, a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if ({"sections/planted.tex", "sections/complex.tex", "figures/corner-activation.tex"} <= en
                and (name == "main.tex" or name.startswith(("sections/", "figures/")))):
            try:
                a = sid_paper(name, a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if ({"sections/extremal.tex", "sections/hierarchies.tex", "figures/giant.tex"} <= en
                and (name == "main.tex" or name.startswith(("sections/", "figures/")))):
            try:
                a = pin_paper(name, a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if ({"sections/01-incidence.tex", "sections/07-algebra.tex", "figures/strict-crosses.tex"} <= en
                and (name == "main.tex" or name.startswith(("sections/", "figures/")))):
            try:
                a = unit_paper(name, a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if ({"03-dihedral.tex", "04-localization.tex", "figures/dihedral-transport.tex"} <= en
                and name != "bibliography.tex"):
            try:
                a = kl_paper(name, a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if ({"sections/05-triangle.tex", "sections/06-witness.tex", "sections/04-walls.tex"} <= en
                and name not in ("paper.bbl", "references.tex")):
            try:
                a = chromatic_paper(name, a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if ({"flags-entropy.tex", "predictor-score.tex", "compression-tree.tex"} <= en
                and name not in ("paper.bbl", "references.tex")):
            try:
                a = ramsey5_paper(name, a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if {"sections/proof-inputs.tex", "sections/01-regime-guide.tex",
                "figures/endpoint-comparisons.tex", "sections/regime-table.tex"} <= en:
            try:
                a = hypercube_paper(name, a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if fixed_ramsey and name != "main.bbl":
            try:
                a = fixed_ramsey_paper(name, a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if ({"sections/01_covering.tex", "sections/02_weights.tex", "figures/coupling.tex"} <= en
                and name != "references.tex"):
            try:
                a = thin_tree_paper(name, a, b, discrete_convexity_words)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if ({"sections/resampling.tex", "sections/trees.tex", "figures/outside-label.tex"} <= en
                and name != "references.tex"):
            try:
                a = thin_tree_paper(name, a, b, second_kahn_kalai_words)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if ({"sections/construction.tex", "sections/homology.tex", "figures/attachments.tex"} <= en
                and name != "references.tex"):
            try:
                a = thin_tree_paper(name, a, b, coboundary_words)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if ({"sections/repair.tex", "sections/foundations.tex", "figures/construction.tex", "figures/switch.tex"} <= en
                and name != "references.tex"):
            try:
                a = thin_tree_paper(name, a, b, ramanujan_words)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if ({"main.tex", "figures/block.tex", "sections/fourier.tex", "sections/graph.tex",
             "sections/threshold.tex", "references.tex"} <= en and name in en):
            try:
                a = monotone_graph_paper(name, a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if ({"main.tex", "introduction.tex", "fourier.tex", "restriction.tex", "completion.tex",
             "references.tex"} <= en and name in en):
            try:
                a = influence_paper(name, a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if ({"paper.tex", "sections/04-local-bases.tex", "sections/07-consequences.tex",
             "figures/double-ray.tex"} <= en and name in en and name.endswith(".tex")):
            try:
                a = matroid_counterexample_paper(name, a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if ({"sections/optimizer.tex", "sections/invariant.tex", "sections/coupling.tex",
             "sections/closure.tex", "figures/splitting.tex"} <= en and name in en and name.endswith(".tex")):
            try:
                a = independent_set_paper(name, a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if ({"sections/adjustment.tex", "sections/triangles.tex", "sections/rounds.tex",
             "sections/completion.tex", "figures/vertex-splitting.tex"} <= en and name in en):
            try:
                a = correspondence_paper(name, a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if ({"sections/rank-limits.tex", "sections/finite.tex", "sections/differentiability.tex",
             "sections/zoom.tex", "sections/spatial.tex", "sections/recurrence.tex",
             "sections/boundary.tex"} <= en and name in en):
            try:
                a = halving_paper(name, a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if ({"sections/tuples.tex", "sections/lifts.tex", "figures/parameter-roles.tex",
             "figures/list-regrouping.tex", "figures/proof-map.tex", "sections/transfer.tex",
             "sections/kernel.tex", "sections/contraction.tex"} <= en and name in en):
            try:
                a = squarediff_paper(name, a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if ({"sections/primes.tex", "sections/lifts.tex", "figures/list-concatenation.tex",
             "sections/kernel.tex", "sections/descent.tex"} <= en and name in en):
            try:
                a = prime_difference_paper(name, a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if ({"sections/tuples.tex", "sections/lifts.tex", "figures/list-regrouping.tex",
             "sections/kernel.tex", "sections/local.tex"} <= en and name in en):
            try:
                a = intersective_paper(name, a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if ({"sections/folding.tex", "sections/splitting.tex", "figures/lifting.tex",
             "sections/residue.tex"} <= en and name in en):
            try:
                a = cycle_edge_paper(name, a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if {"paper.tex", "triangle-figure.tex"} <= en and name in en:
            try:
                a = paired_paper(name, a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if ({"sections/products.tex", "sections/local.tex", "sections/contradiction.tex",
             "sections/reduction.tex", "macros.tex"} <= en and name not in {"macros.tex", "main.bbl"}):
            try:
                a = circulant_paper(name, a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if ({"sections/selector.tex", "sections/rounding.tex", "figures/one-level-delay.tex"} <= en
                and name != "references/bibliography.tex"):
            try:
                a = selector_threshold_paper(name, a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if name == "main.tex" and r"\label{eq:q-definition}" in a and r"\label{prop:transfer}" in a:
            try:
                a = graph_threshold_paper(a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if ({"sections/tree_geometry.tex", "sections/signing_interface.tex",
             "figures/metric_geometry.tex"} <= en and name != "main.bbl"):
            if name == "macros.tex":
                for decl in ("norm", "abs", "ip"):
                    pattern = r"\\DeclarePairedDelimiterX?\{\\" + decl + r"\}.*"
                    if (len(re.findall(pattern, a)) != 1
                            or re.findall(pattern, a) != re.findall(pattern, b)):
                        errors.append([name, "Paired delimiter differs", decl])
            else:
                try:
                    a = thin_tree_paper(name, a, b, constructive_tree_words)
                except ValueError as exc:
                    errors.append([name, str(exc)])
        if ({"sections/hierarchy_dual.tex", "sections/hierarchy_assigned_order.tex",
             "figures/packing_hierarchy.tex"} <= en and name != "main.bbl"):
            try:
                a = thin_tree_paper(name, a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if ({"02-pruning.tex", "03-incompatibility.tex",
             "figures/pruning.tex"} <= en and name != "main.bbl"):
            try:
                a = neighborhood_paper(name, a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if ({"sections/03-stencil.tex", "sections/05-paths.tex",
             "figures/synchronization.tex"} <= en and name != "main.bbl"):
            try:
                a = euclidean_ramsey_paper(name, a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if ({"sections/sparse-cones.tex", "sections/secants.tex", "figures/motion-partition.tex"} <= en
                and (name == "paper.tex" or name.startswith(("sections/", "figures/")))):
            try:
                a = hd_paper(name, a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if ({"sections/05-dichotomy.tex", "sections/06-perturbation.tex", "figures/norm-band.tex"} <= en
                and (name == "paper.tex" or name.startswith(("sections/", "figures/")))):
            try:
                a = wd_paper(name, a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if ({"sections/00-introduction.tex", "foundations/07-lifting.tex", "figures/proof-route.tex",
             "foundations/figures/patch-coordinates.tex"} <= en
                and (name == "main.tex" or name.startswith(("sections/", "figures/", "foundations/")))):
            try:
                a = ap_paper(name, a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if ({"sections/rigidity.tex", "sections/angular.tex",
             "figures/moser-placement.tex", "figures/exclusion-continuum.tex"} <= en
                and (name == "main.tex" or name.startswith(("sections/", "figures/")))):
            try:
                a = euclidean_paper(name, a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if ({"sections/04-list-transfer.tex", "sections/06-routing.tex",
             "sections/07-separability.tex", "figures/three-districts.tex"} <= en
                and (name == "main.tex" or name.startswith(("sections/", "figures/")))):
            try:
                a = list_coloring_paper(name, a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if ({"sections/matrix-trees.tex", "sections/matrix-rank.tex",
             "sections/12b-asymmetric.tex", "sections/15-measures.tex"} <= en and name in en
                and name != "preamble.tex"):
            try:
                a = verdiere_paper(name, a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if ({"sections/01-history.tex", "sections/03-frame-laws.tex",
             "sections/13-rare-overlap.tex", "sections/14-parameters.tex"} <= en and name in en
                and name != "preamble.tex"):
            try:
                a = hadwiger_paper(name, a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if ({"sections/six-labels.tex", "sections/ten-labels.tex",
             "figures/partner-blocks.tex", "figures/partner-links.tex"} <= en and name in en
                and name != "preamble.tex"):
            try:
                a = borsuk_paper(name, a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if ({"sections/02-word-rule.tex", "sections/07-three-dimensions.tex",
             "figures/proof-route.tex", "figures/rigidity.tex"} <= en and name in en):
            try:
                a = tiling_paper(name, a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if ({"sections/ergodic.tex", "sections/rows.tex", "sections/localization.tex",
             "figures/row-chronology.tex", "figures/frozen-depths.tex"} <= en and name in en):
            try:
                a = triple_mixing(name, a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if ({"sections/analytic.tex", "sections/arithmetic.tex", "sections/transfer.tex",
             "sections/local.tex", "sections/completion.tex"} <= en and name in en):
            try:
                a = distinct_slopes(name, a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if ({"sections/06-activation.tex", "sections/07-lower-length.tex"} <= en
                and name in en):
            try:
                a = fourfold_ergodic(name, a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if ({"sections/selected.tex", "sections/packing.tex", "figures/square.tex"} <= en
                and name in en):
            try:
                a = pointwise_multiple(name, a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if ({"classification.tex", "nonpisot.tex", "salem.tex", "certificate.tex"} <= en
                and name in en):
            try:
                a = bernoulli_convolution(name, a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if ({"sections/04-switching.tex", "sections/05-words.tex",
             "sections/07-obstruction.tex"} <= en and name in en):
            try:
                a = positive_volume(name, a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if ({"clock-figure.tex", "construction.tex", "orbits.tex", "entropy.tex",
             "homology.tex"} <= en and name in en):
            try:
                a = entropy_counter(name, a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if (name == "main.tex" and en == {"main.tex"} and
                r"\label{cor:quantum}" in a and r"\label{lem:bounded-modes}" in a):
            try:
                a = triangle_ergodicity(a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if {"sections/rigidity.tex", "sections/energy.tex", "sections/geometry.tex",
                "sections/conclusion.tex", "sections/introduction.tex"} == {
                    t for t in en if t.startswith("sections/")}:
            try:
                a = weak_mixing_sections(name, a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if {"sections/02-affine.tex", "sections/03-dynamics.tex", "figures/interval-gluing.tex"} <= en:
            try:
                a = persistence_sections(name, a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if {"sections/permanence.tex", "sections/affine.tex", "figures/intervals.tex"} <= en:
            try:
                a = uniform_permanence(name, a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if {"sections/pairs.tex", "sections/windows.tex", "sections/types.tex", "sections/entropy.tex"} <= en:
            try:
                a, b = entropy_rate(name, a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if {"sections/01-introduction.tex", "sections/11-sign-test.tex", "figures/mesh.tex"} <= en:
            try:
                a = billiard_rigidity(name, a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if {"sections/caustics.tex", "sections/joint.tex", "figures/phase-to-caustic.tex"} <= en:
            try:
                a = caustic_collar(name, a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if {"sections/cancellation.tex", "sections/local-scarcity.tex", "figures/bridge-sweep.tex"} <= en:
            try:
                a = standard_map(name, a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if {"sections/03-arrays.tex", "sections/04-operators.tex", "figures/operator-square.tex"} <= en:
            try:
                a = multiple_mixing(name, a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if {"sections/02-passages.tex", "sections/03-signals.tex", "sections/04-blocks.tex"} <= en:
            try:
                a = three_torus(name, a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if {"sections/arcs.tex", "figures/half-arcs.tex", "sections/fitting.tex"} <= en:
            try:
                a = lienard(name, a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if {"sections/03-separation.tex", "figures/retained-charges.tex",
                "sections/11-counting.tex"} <= en:
            import limit_cycles
            try:
                a = limit_cycles.compare(name, a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if {"sections/01-residual-spheres.tex", "sections/07-beta-mixture.tex"} <= en:
            import subsphere
            try:
                a = subsphere.compare(a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if {"sections/03-critical-radius.tex", "sections/06-fiber.tex"} <= en:
            import replacement
            try:
                a = replacement.compare(a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if {"sections/positive-caps.tex", "sections/riesz.tex"} <= en:
            import cap_projection
            try:
                a = cap_projection.compare(a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if {"sections/02-dyadic.tex", "sections/14-cell-correction.tex"} <= en:
            import localization
            try:
                a = localization.compare(a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if {"sections/02-replicas.tex", "sections/03-gaussian.tex"} <= en:
            import replicas
            try:
                a = replicas.compare(a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if {"figures/block-scaling.tex", "sections/streaming.tex"} <= en:
            import regression
            try:
                a = regression.compare(a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if {"figures/divergence-trace-opening.tex", "figures/implementation-two-depths.tex"} <= en:
            import logconcave
            try:
                a = logconcave.compare(a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if name == "sections/evaluation.tex" and "figures/epoch-path.tex" in en:
            try:
                one_tape_schedule(a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if {"sections/02-macrograph.tex", "sections/09-inner-gadget.tex", "sections/11-weak-nash.tex"} <= en:
            try:
                a = ppad_annotations(a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if {"sections/04-moments.tex", "figures/pairings.tex", "sections/06-completion.tex"} <= en:
            try:
                a = depth_five_annotations(a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if {"figures/suffix-decoder.tex", "sections/decoder.tex", "sections/inner-split.tex"} <= en:
            try:
                a = height_three_annotations(a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if {"figures/episode-schedule.tex", "figures/proof-stages.tex", "sections/04-scales.tex"} <= en:
            try:
                a = height_four_annotations(a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if {"sections/clock.tex", "sections/aligned.tex", "sections/parameters.tex", "sections/outer.tex"} <= en:
            try:
                a = monoid_height_annotations(a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if {"figures/sort-gadget.tex", "sections/06-subcubic-realization.tex"} <= en:
            try:
                a = variable_wl_annotations(a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if {"sections/02-compression.tex", "sections/04-diagonal.tex", "sections/05-transfer.tex"} <= en and name != "references.tex":
            try:
                wl_time_annotations(a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if {"sections/05-projection.tex", "sections/07-identification.tex"} <= en and name.startswith("sections/"):
            try:
                b = identification_annotations(a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if name == "figures/helper-incidence.tex" and "sections/03-parity-lifts.tex" in en:
            try:
                b = parity_helper(a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if {"sections/02-wl-tests.tex", "sections/03-parity-lifts.tex", "sections/04-separator.tex"} <= en and name.startswith("sections/"):
            try:
                parity_annotations(a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if {"sections/01-construction.tex", "sections/02-recurrences.tex", "sections/03-separation.tex"} <= en and name.startswith("sections/"):
            try:
                sensitivity_annotations(a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if {"sections/triples.tex", "sections/slice.tex", "sections/exact-sampling.tex"} <= en and name.startswith("sections/"):
            try:
                b = switch_annotations(a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if ("sections/04-packing-prices.tex" in en and "sections/07-pivots.tex" in en
                and "sections/08-reflection.tex" in en and name.startswith("sections/")):
            try:
                tensor_labels(a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if ("sections/synchronization.tex" in en and "sections/network.tex" in en
                and "sections/synthesis.tex" in en and name.startswith("sections/")):
            try:
                b = fourier_annotations(a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if "figures/tour-test-ports.tex" in en and "figures/corner-reduction.tex" in en:
            try:
                if name.startswith("figures/"):
                    a, b = liveness_picture(a, b)
                if name.startswith("sections/"):
                    b = liveness_annotations(a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if name == "sections/diagrams.tex" and "figures/nesting-budget.tex" in en:
            try:
                b = missing_predicate(a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if "figures/collective.tex" in en and "sections/02-counts.tex" in en:
            try:
                if name.startswith("figures/"):
                    a, b = superstring_picture(a, b)
                if name.startswith("sections/"):
                    b = superstring_annotations(a, b)
            except ValueError as exc:
                errors.append([name, str(exc)])
        if "figures/grade-coupling.tex" in en and "sections/04-edge-recovery.tex" in en:
            if name.startswith("sections/"):
                try:
                    b = grading_annotations(a, b)
                except ValueError as exc:
                    errors.append([name, str(exc)])
        if "figures/matching-cells.tex" in en and "sections/matching-smoothing.tex" in en:
            if name.startswith("sections/"):
                try:
                    b = matching_annotations(a, b)
                except ValueError as exc:
                    errors.append([name, str(exc)])
            if name == "figures/matching-cells.tex":
                # One edge label is an inline TikZ node.
                b = b.replace(r"node[midway,above] {$e=uv$ 不一致}",
                              r"node[midway,above] {$e=uv$: disagreement}")
        if "figures/survivors.tex" in en and "sections/derandomization.tex" in en:
            if name.startswith("sections/"):
                try:
                    b = threshold_annotations(a, b)
                    if name == "sections/certificates.tex":
                        coefficient_tables(a, b)
                except ValueError as exc:
                    errors.append([name, str(exc)])
        if "figures/budget.tex" in en and "sections/strictness.tex" in en:
            if name.startswith("sections/"):
                try:
                    b = recovery_annotations(a, b)
                except ValueError as exc:
                    errors.append([name, str(exc)])
        if split_report:
            if name == entry:
                for mark in (r"\let\ReportTitle\@title", r"\let\ReportAuthor\@author",
                             r"\let\maketitle\ReportHeading", "\\BeginReport\n\\input{part-1}",
                             r"\addcontentsline{toc}{section}{概要}",
                             r"\addcontentsline{toc}{section}{报告}"):
                    if b.count(mark) != 1:
                        errors.append([name, "missing combined title or bookmark", mark])
            if name == "summary.tex" and (re.findall(r"\\hypertarget\{([^}]*)\}", a)
                                          != re.findall(r"\\hypertarget\{([^}]*)\}", b)):
                errors.append([name, "summary links"])
            if name == "part-1.tex":
                # The source cites the nine tagged displays in prose, e.g.
                # "(2)", never with \eqref. Drop the repeated ToC heading
                # from this comparison, including its copy of (4).
                plain = re.sub(r"\\addcontentsline\{toc\}\{subsection\}\{[^}]+\}", "", b)
                if (re.findall(r"\(([1-9])\)", MATH.sub("", a))
                        != re.findall(r"（([1-9])）", MATH.sub("", plain))):
                    errors.append([name, "manual equation references"])
                if (re.findall(r"\\tag\{([1-9])\}", a)
                        != re.findall(r"\\hypertarget\{eq-([1-9])\}", b)):
                    errors.append([name, "manual equation anchors"])
        # Standalone PDF originals redrawn as editable TikZ. Preserve
        # the placement, source width, figure caption and reference target.
        figures = {
            "sections/synchronization.tex": (("sectors", r".92\linewidth"),),
            "sections/02_restriction.tex": (("reverse_paths", r"\textwidth"),),
            "latex/sections/02_setup.tex": (("parked_tree", r".94\textwidth"), ("budget_flow", r".98\textwidth")),
            "sections/00_introduction.tex": (("proof-map", r"\textwidth"), ("potential-replacement", r"\textwidth")),
            "sections/09_ledger.tex": (("proof-map", r"\textwidth"), ("potential-replacement", r"\textwidth")),
            "sections/linearization.tex": (("depth-blocks", r".95\linewidth"),),
            "sections/counting.tex": (("counting-blocks", r"\linewidth"),),
            "figures/lens-slices.tex": (("lens-slices", r"\linewidth"),),
            "sections/lens.tex": (("lens-boundary-law", r"\textwidth"),),
            "sections/simplex.tex": (("feasible-simplex-deficit", r"\textwidth"),),
        }
        if name in figures:
            for fig, width in figures[name]:
                old = r"\includegraphics[width=" + width + "]{figures/" + fig + ".pdf}"
                if old not in a:
                    continue
                new = r"\resizebox{" + width + r"}{!}{\input{figures/" + fig + ".tikz}}"
                if a.count(old) != 1 or b.count(new) != 1:
                    errors.append([name, "vector figure reference", fig])
                    continue
                key = "figures/" + fig
                diagram, digest = read(translated / (key + ".tikz"))
                if fig == "sectors":
                    try:
                        fourier_sectors(diagram)
                    except ValueError as exc:
                        errors.append([name, str(exc)])
                if not HAN.search(diagram) or len(TIKZ.findall(diagram)) != 1:
                    errors.append([name, "missing translated TikZ figure", fig])
                base = original.parent if name == "sections/02_restriction.tex" and fig == "reverse_paths" else original
                files[key + ".pdf"] = dict(target=key + ".tikz",
                    source_sha256=hashlib.sha256((base / (key + ".pdf")).read_bytes()).hexdigest(),
                    translation_sha256=digest, counts=dict(redrawn_figures=1))
                totals["redrawn_figures"] += 1
                b = b.replace(new, old)
        if name == "glyphtounicode.tex" and ah != bh:
            errors.append([name, "pdfTeX glyph definitions changed"])
        if name == "companion-references.tex":
            # The companion file maps labels to numbers and theorem kinds.
            # Only the displayed kind and two diagnostics may be translated.
            expected = (a.replace("{Theorem}", "{定理}").replace("{Corollary}", "{推论}")
                        .replace("Missing companion label", "缺少配套论文标签")
                        .replace("Missing companion type", "缺少配套论文条目类型")
                        .replace("Regenerate the shipped numeric map.", "请重新生成随文的编号表。"))
            if expected != b:
                errors.append([name, "companion number or kind changed"])
        if name in {"glyph-unicode.tex", "glyph-mappings.tex"} and ah != bh:
            errors.append([name, "glyph mapping changed"])
        if name == "sections/08-certificate.tex":
            listing = r"\lstinputlisting[language=Python]"
            if (a.count(listing + "{../verification/verify.py}") != 1 or
                    b.count(listing + "{../../original/0136/verification/verify.py}") != 1):
                errors.append([name, "verification source changed"])
            b = b.replace(listing + "{../../original/0136/verification/verify.py}",
                          listing + "{../verification/verify.py}")
        if name == "preamble.tex":
            if re.findall(r"\\usepackage\[[^]]*\]\{natbib\}", a) != re.findall(
                    r"\\usepackage\[[^]]*\]\{natbib\}", b):
                errors.append([name, "natbib options changed"])
            # 0301. Only the two system maps in this pdfTeX preamble
            # are not source inputs for the XeLaTeX edition.
            if ({"sections/05-dichotomy.tex", "sections/06-perturbation.tex", "figures/norm-band.tex"} <= en
                    and not {"glyphtounicode.tex", "glyphtounicode-cmex.tex"} & en):
                a = a.replace("\\input{glyphtounicode.tex}\n\\input{glyphtounicode-cmex.tex}\n", "")
            # A system pdfTeX character map has no XeTeX counterpart.
            # 0234: the pdfTeX system glyph map and the title-only
            # center environment are replaced by ctexart's title.
            if (r"\newcommand{\Zanc}{\mathrm{Z}}" in a and
                    "glyphtounicode.tex" not in en and r"\pdfglyphtounicode" in a):
                a = a.replace("\\input{glyphtounicode}\n", "")
                a = re.sub(r"\\makeatletter\s*\\renewcommand\{\\@maketitle\}\{%?\s*"
                           r"\\newpage\s*\\null\s*\\vskip 2em\s*\\begin\{center\}%?\s*"
                           r"\{\\LARGE \\@title\\par\}%?\s*\\vskip 0\.8em\s*"
                           r"\{\\large \\@author\\par\}%?\s*\\vskip 0\.5em\s*"
                           r"\{\\@date\\par\}%?\s*\\end\{center\}%?\s*"
                           r"\\vskip 1em\s*\}\s*\\makeatother", "", a)
            if "glyphtounicode.tex" not in en and a.rstrip().endswith("\\pdfgentounicode=1\n\\input{glyphtounicode}"):
                a = a.rstrip().removesuffix("\\pdfgentounicode=1\n\\input{glyphtounicode}")
            if re.findall(r"^\\renewcommand\{\\AA\}.*$",a,re.M) != re.findall(r"^\\renewcommand\{\\AA\}.*$",b,re.M):
                errors.append([name, "affine space macro"])
        if separate_bib and name == "latex/references.tex":
            a = r"\input{references}"
        if name in {"macros.tex", "preamble.tex", "latex/common.tex"}:
            if preamble(a) != preamble(b):
                errors.append([name, "math macros, theorem or equation numbering"])
            for heading in re.findall(r"\\newtheorem\{[^}]*\}(?:\[[^]]*\])?\{([^}]*)\}", b):
                if not HAN.search(heading):
                    errors.append([name, "untranslated theorem name", heading])
        if name == "common.tex" and r"\usepackage{mathpazo}" in a and r"\newcommand{\CNF}" in a:
            if preamble(a) != preamble(b):
                errors.append([name, "math macros, theorem or equation numbering"])
        if name == "latex/common.tex":
            # Math declarations and theorem names were checked above.
            # Exclude only the engine-specific front matter of 0219.
            if r"\numberwithin{equation}{section}" in a and r"\numberwithin{equation}{section}" in b:
                a, b = (x[x.index(r"\numberwithin{equation}{section}"):] for x in (a, b))
        translated_node_blocks = {}
        if name == entry:
            pa, a = a.split(MARKER)
            pb, b = b.split(MARKER)
            artin_v1 = ah == "f4d02dab3453c2117a96893d53a7611135639bfeb517d52cd08cc77df62c273f"
            bsd_number_fields_v1 = ah == "a662cbbd56ad64324d16bd596c1aefd145dbedad208b189cec1fde0b36736ee4"
            bsd_equivariant_v1 = ah == "889a1afc9872aa783b6d3a0b364709e44f27f34dfe6f414ed85879bacedcd347"
            bsd_elliptic_v1 = ah == "aed04b659489a61b29f60468dd783f064006a3be8a8d4d2bfd4723ada09a34dd"
            synthetic_rr_v1 = ah == "4451ae992822dce548aab3df5862002a4883bafec0f4478838a4e368aac8f36f"
            synthetic_galois_v1 = ah == "1365ce044c69c6e21c1a6bf1f04b5b98850cac75a5b281a5fb5262a23d38b27a"
            synthetic_periods_v1 = ah == "48befb921e0e809fb6eb6ee05bafb896bf20847ce1a5fceab903a799ed10f9b3"
            synthetic_lfunctions_v1 = ah == "b16e68addb25aa6f264e064f3fcb8b9ae0110fb1ffc1ad444e615012be8e8d88"
            tensor_series = {
                "061bc003ec328bef52c070bbefad9ad74d4ecad69e4c49f8e1c7923a3107cec9": 782,
                "4d589616348d3999a73fc82d22f54684a994a9136f65e838ad18a7ef1ef3b313": 784,
                "cf6c04e2bb03a99207733e9850fdd4eadc4dfadf6ca84197f20737e71dc10add": 789,
                "79386693ac557ae9d97913569b4b9e644b32945f2b0b02a2d04ff19936ae5e47": 798,
                "69896feb5da5e1f7bf0211afbd6d26dd8cfc519275dbccf8f15f0c941738e14b": 796,
                "26cb5b03bbd02f660344eb0ad64bbb7dffc5fa3bf1ccd2a97ee444f698a9c70a": 804,
            }
            if ah in tensor_series:
                # prepare() restores translated literals for exact math and geometry
                # comparisons. Check the language of the nodes as actually printed.
                if NODE.search(b):
                    translated_node_blocks = {
                        i: NODE.findall(t) for i, t in enumerate(paragraphs(b), 1)
                        if NODE.search(t)
                    }
                from tensor_curve import prepare
                try:
                    pa, a, pb, b = prepare(pa, a, pb, b, tensor_series[ah], ah)
                except ValueError as exc:
                    errors.append([name, str(exc)])
            if synthetic_lfunctions_v1:
                from synthetic_lfunctions import prepare
                try:
                    pa, a, pb, b = prepare(pa, a, pb, b)
                except ValueError as exc:
                    errors.append([name, str(exc)])
            if synthetic_periods_v1:
                from synthetic_periods import prepare
                try:
                    pa, a, pb, b = prepare(pa, a, pb, b)
                except ValueError as exc:
                    errors.append([name, str(exc)])
            if synthetic_galois_v1:
                from synthetic_galois import prepare
                try:
                    pa, a, pb, b = prepare(pa, a, pb, b)
                except ValueError as exc:
                    errors.append([name, str(exc)])
            if synthetic_rr_v1:
                from synthetic_rr import panel_titles, prepare
                try:
                    pa, a, pb, b = prepare(pa, a, pb, b)
                except ValueError as exc:
                    errors.append([name, str(exc)])
            if bsd_elliptic_v1:
                from bsd_elliptic import prepare
                try:
                    pa, a, pb, b = prepare(pa, a, pb, b)
                except ValueError as exc:
                    errors.append([name, str(exc)])
            if bsd_equivariant_v1:
                from bsd_equivariant import prepare
                try:
                    pa, a, pb, b = prepare(pa, a, pb, b)
                except ValueError as exc:
                    errors.append([name, str(exc)])
            if bsd_number_fields_v1:
                from bsd_number_fields import prepare
                try:
                    pa, a, pb, b = prepare(pa, a, pb, b)
                except ValueError as exc:
                    errors.append([name, str(exc)])
            if artin_v1:
                from artin_interpolation import prepare
                try:
                    pa, a, pb, b = prepare(pa, a, pb, b)
                except ValueError as exc:
                    errors.append([name, str(exc)])
            # TeX distribution inputs such as glyphtounicode are not
            # source modules. Match only project preamble includes.
            def modules(src):
                return [v for v in INPUT.findall(src) if v in en or v+".tex" in en]
            if modules(pa) != modules(pb):
                errors.append([name, "preamble input order"])
            # Preserve macro input paths in the inventory and count them
            # together with the rest of the document inputs.
            a = "".join(r"\input{" + path + "}" for path in modules(pa)) + a
            b = "".join(r"\input{" + path + "}" for path in modules(pb)) + b
            if bibtex and not separate_bib and not root_loader:
                # Check style and path separately; only normalize the citation loader.
                if bib[1] == "bibliography":
                    a = a.replace(r"\bibliography{bibliography}", r"\bibliography{references}")
                if bib[1] in ("references/literature", "refs/sources", "sources/references"):
                    a = a.replace(r"\bibliography{" + bib[1] + "}", r"\bibliography{references}")
                if bib[1] == "refs":
                    a = a.replace(r"\bibliography{refs}", r"\bibliography{references}")
                if style == "plainnat" and bib[1] == "references/references":
                    a = a.replace(r"\bibliography{references/references}", r"\bibliography{references}")
                if style in {"plainnat", "abbrvnat"}:
                    a = a.replace(r"\bibliographystyle{" + style + "}", r"\bibliographystyle{plain}")
                    if re.findall(r"\\usepackage\[[^]]*\]\{natbib\}",pa) != re.findall(r"\\usepackage\[[^]]*\]\{natbib\}",pb):
                        errors.append([name,"natbib options changed"])
                if style == "abbrv" and bib[1] == "references":
                    a = a.replace(r"\bibliographystyle{abbrv}", r"\bibliographystyle{plain}")
                if style == "amsplain" and bib[1] == "references":
                    a = a.replace(r"\bibliographystyle{amsplain}",r"\bibliographystyle{plain}")
                if style in {"alpha", "plainurl"}:
                    a = a.replace(r"\bibliographystyle{plainurl}", r"\bibliographystyle{alpha}")
                    a = a.replace("\\bibliographystyle{alpha}\n\\begingroup\n\\raggedright\n\\bibliography{references}\n\\endgroup",
                                  "\\bibliographystyle{plain}\n\\bibliography{references}")
                    a = a.replace(r"\bibliographystyle{alpha}", r"\bibliographystyle{plain}")
                if style == "alphaurl":
                    a = a.replace(r"\bibliographystyle{alphaurl}", r"\bibliographystyle{amsplain}")
                if style in {"amsplain", "alphaurl"}:
                    a = a.replace("\\bibliographystyle{amsplain}\n\\bibliography{references/references}",
                                  "\\bibliographystyle{plain}\n\\bibliography{references}")
                a = a.replace(r"{\raggedright\bibliography{references}}", r"\bibliography{references}")
                heading = "\\let\\packingbibsection\\bibsection\n\\renewcommand{\\bibsection}{\n  \\packingbibsection\n  \\addcontentsline{toc}{section}{\\refname}\n}"
                if heading in a and heading in b:
                    a = a.replace(heading, "")
                    b = b.replace(heading, "")
                sep = r"\setlength{\bibsep}{4pt plus 1pt minus 1pt}"
                if sep in a and sep in b:
                    a = a.replace(sep, "")
                    b = b.replace(sep, "")
                a = a.replace("\\bibliographystyle{plain}\n\\begingroup\n\\raggedright\n\\bibliography{references}",
                              "\\begingroup\n\\raggedright\n\\bibliographystyle{plain}\n\\bibliography{references}")
                a = a.replace("\\bibliographystyle{plain}\n\\par\n\\begingroup\n\\small\n\\bibliography{references}",
                              "\\par\n\\begingroup\n\\small\n\\bibliographystyle{plain}\n\\bibliography{references}")
                a = a.replace("\\bibliographystyle{plain}\n\\begingroup\n\\small\n\\raggedright\n\\bibliography{references}",
                              "\\begingroup\n\\small\n\\raggedright\n\\bibliographystyle{plain}\n\\bibliography{references}")
                a, n = re.subn(r"\\bibliographystyle\{plain\}\s*\\bibliography\{references\}",
                               lambda _: r"\input{references}", a)
                if n != 1 or r"\bibliography{" in b:
                    errors.append([name, "expected one BibTeX source and one translated input"])
                b = b.replace(r"\input{references.tex}", r"\input{references}")
            if re.search(r"\\documentclass(?:\[[^]]+\])?\{amsart\}", pa) and re.search(r"\\end\{abstract\}\s*\\maketitle", a):
                # amsart prints the title after collecting the abstract,
                # ctexart emits it before the abstract. Check both positions.
                if not re.search(r"\\end\{abstract\}\s*\\maketitle", a) or not re.search(
                        r"\\maketitle.*?\\begin\{abstract\}", b, re.S):
                    errors.append([name, "title/abstract placement"])
                a = a.replace("\\end{abstract}\n\\maketitle", r"\end{abstract}").replace(
                    r"\begin{abstract}", r"\maketitle\begin{abstract}")
            if re.search(r"\\documentclass\[(?:11pt|11pt,reqno)\]\{amsart\}", pa) and r"\subjclass" in pa:
                msc = re.search(r"\\subjclass\[(\d+)\]\{([^}]+)\}", pa)
                if not msc or not all(v in b for v in (msc[1], *re.findall(r"\d+[A-Z]\d+",msc[2]))):
                    errors.append([name, "MSC codes"])
                if "关键词" not in b or "数学主题分类" not in b:
                    errors.append([name, "missing keywords or MSC"])
            when = re.search(r"\\date\{([A-Za-z]+) (\d+), (\d{4})\}", pa)
            if when:
                month, day, year = when.groups()
                months = "January February March April May June July August September October November December".split()
                date = f"{year}年{months.index(month)+1}月{int(day)}日"
                if r"\date{" + date + "}" not in re.sub(r"\s+", "", pb):
                    errors.append([name, "date mismatch"])
            title_math = [features(manuscript_title(p))["inline"] for p in (pa, pb)]
            if title_math[0] != title_math[1]:
                errors.append([name, "title math differs"])
            if preamble(pa) != preamble(pb):
                errors.append([name, "author, math macros, theorem or equation numbering"])
            if not HAN.search(manuscript_title(pb)) or not (
                    re.search(r"\\date\{[^}]+\}", pb) or
                    ((artin_v1 or bsd_number_fields_v1 or bsd_equivariant_v1 or bsd_elliptic_v1
                      or synthetic_rr_v1 or synthetic_galois_v1 or synthetic_periods_v1
                      or synthetic_lfunctions_v1)
                     and r"\date{}" in pa and r"\date{}" in pb)):
                errors.append([name, "Chinese title or date absent"])
        if name == entry and "\n\n" not in a.strip():
            # Make typesetting-only blanks around title / abstract / table of contents
            # independent of the source's blank lines. Chapter files stay paragraph-aligned.
            a, b = (re.sub(r"\n\s*\n", "\n", x) for x in (a, b))
        listings = re.compile(r"\\begin\{lstlisting\}.*?\\end\{lstlisting\}", re.S)
        errors.extend([name, msg] for msg in guard_hellinger(a, b))
        source_code, translated_code = listings.findall(a), listings.findall(b)
        if source_code or translated_code:
            if len(source_code) != len(translated_code):
                errors.append([name, "pseudocode count"])
            for j, (src, tr) in enumerate(zip(source_code, translated_code), 1):
                pair = tuple(hashlib.sha256(code.encode()).hexdigest() for code in (src, tr))
                if pair not in REVIEWED_LISTINGS:
                    errors.append([name, j, "unreviewed pseudocode or caption change"])
        left, right = map(paragraphs, (a, b))
        counts = Counter(blocks=len(left))
        if name == "sections/certificates.tex" and "figures/survivors.tex" in en and "sections/derandomization.tex" in en:
            data = re.findall(r"\\endfoot(.*?)\\end\{longtable\}", a, re.S)
            counts["longtables"] = len(data)
            counts["longtable_data_rows"] = sum(len(rows.strip().splitlines()) for rows in data)
        if source_code:
            counts["pseudocode"] = len(source_code)
        if len(left) != len(right):
            errors.append([name, "blank-line blocks", len(left), len(right)])
        for idx, (x, y) in enumerate(zip(left, right), 1):
            if BIB.search(x):
                if "figures/grade-coupling.tex" in en and name == "references.tex":
                    try:
                        y = grading_titles(x, y)
                    except ValueError as exc:
                        errors.append([name, idx, str(exc)])
                titles = TITLE.findall(y)
                if len(titles) != 1 or not HAN.search(titles[0]):
                    errors.append([name, idx, "missing Chinese bibliography title"])
                elif (name.endswith(".bbl") or name == "../references/references.tex"
                      or (name == "references/bibliography.tex" and "sections/selector.tex" in en)
                      or (name == "references.tex" and "figures/switch.tex" in en and "sections/repair.tex" in en)
                      or (name == "references.tex" and "figures/attachments.tex" in en and "sections/construction.tex" in en)
                      or (name == "references.tex" and "figures/outside-label.tex" in en and "sections/resampling.tex" in en)
                      or (name == "references.tex" and "figures/coupling.tex" in en and "sections/01_covering.tex" in en)
                      or ("figures/grade-coupling.tex" in en and name == "references.tex"
                          and r"\bibitem{Kane2011}" not in x)) and (
                        features(titles[0])["inline"] != features(x)["inline"]):
                    errors.append([name, idx, "bibliography title math differs"])
                y = re.sub(TITLE.pattern + r"\n?", "", y).strip()
                if x.startswith(r"\begin{thebibliography}"):
                    y = y.replace(r"\addcontentsline{toc}{section}{参考文献}",
                                  r"\addcontentsline{toc}{section}{References}", 1)
                if x.strip() != y:
                    errors.append([name, idx, "original citation altered"])
            elif name.endswith(".bbl") and idx == 1 and style in {"plainnat", "abbrvnat"}:
                # natbib supplies the URL/DOI definitions before item 1.
                if x != y or not x.startswith(r"\begin{thebibliography}"):
                    errors.append([name, idx, "natbib bibliography preamble altered"])
            elif not HAN.search(y) and x.strip() != y.strip() and re.search(r"[A-Za-z]{4}", x):
                errors.append([name, idx, "missing Chinese prose"])
            elif (x == y and any(x in code for code in source_code)):
                # Code-only blocks such as "function low" were checked above.
                pass
            elif not HAN.search(y) and re.search(
                r"\b[a-zA-Z]{3,}\s+[a-zA-Z]{3,}\b",
                # Standalone drawing options include "line width" and "inner sep".
                # Skip only the options, not the nodes or any caption.
                tikz_prose(x)):
                errors.append([name, idx, "untranslated block"])
            nodes = NODE.findall(y)
            if idx in translated_node_blocks:
                printed = translated_node_blocks[idx]
                if [k for k, _ in printed] != [k for k, _ in nodes]:
                    errors.append([name, idx, "TikZ node placement changed during normalization"])
                nodes = printed
            if any(not (name == "figures/coupling.tex" and "sections/01_covering.tex" in en
                        and label == tr and label in {r"\scriptsize 0", r"\scriptsize 1"})
                   # A nested TikZ tree is read as one node. "child" and "node"
                   # are syntax when every actual label is a math formula.
                   and not (label == tr and math_only_tree(label))
                   and not (label == tr == r"\name" and name == "figures/collective.tex"
                        and r"\foreach \j/\name in {1/顶层,4/中层,7/底层}" in x)
                   and not (name == entry and synthetic_rr_v1 and label == tr == r"\titletext"
                            and panel_titles(x) and panel_titles(y))
                   and not (label == tr == r"\lab" and r"\foreach \y/\lab in {2/{$R$},1/{$\sigma(R)$},0/{$\sigma(R)-R$}}" in x)
                   and re.search(r"[A-Za-z]{3}", re.sub(r"\\(?:quad|qquad|strut)\b", "", MATH.sub("", label))) and not HAN.search(tr)
                   for (_, label), (_, tr) in zip(NODE.findall(x), nodes)):
                errors.append([name, idx, "untranslated TikZ node"])
            if any(not HAN.search(c) for c in re.findall(r"\\caption\{([^\n]*)", y)):
                errors.append([name, idx, "untranslated caption"])
            if name == "figures/trace-survival.tex":
                def geometry(t):
                    return re.findall(r"\\(?:fbox|centering|parbox\{[^}]+\}|smallskip|par\b|textbf|quad)|\\\\(?:\[\d+pt\])?", t)
                if geometry(x) != geometry(y):
                    errors.append([name, idx, "diagram layout"])
            if doubled_comparison(y):
                errors.append([name, idx, "check repeated comparison and bound placement"])
            u, v = features(x), features(y)
            for field, items in u.items():
                counts[field] += len(items)
                if items != v[field]:
                    errors.append([name, idx, field, len(items), len(v[field])])
            labels.extend(v["labels"])
            for command, group in v["references"]:
                # cleveref accepts comma-separated lists. Keep the original
                # order and the full group for bilingual comparison above.
                keys_in_group = group.split(",") if command in ("cref", "Cref") else [group]
                refs.update(k.strip() for k in keys_in_group)
            refs.update(v["hyperrefs"])
            keys.extend(v["bibitems"])
            cited.update(key for _, _, group in v["citations"] for key in group)
            included.update(k if k.endswith(".tex") else k+".tex" for k in v["inputs"])
        if name in {"glyph-unicode.tex", "glyph-mappings.tex"} and ah == bh:
            # The distribution provides this table. Its local wrapper
            # is byte-identical and only runs with pdfTeX.
            included.discard("glyphtounicode.tex")
        if name == "preamble.tex" and "glyphtounicode.tex" in en:
            # This other mapping is a TeX Live input, not a manuscript file.
            if "glyphtounicode-cmex.tex" not in en:
                included.discard("glyphtounicode-cmex.tex")
        if len(TIKZ.findall(a)) > counts["tikz_geometry"] or len(TIKZ.findall(b)) > counts["tikz_geometry"]:
            # Some standalone pictures include blank lines between groups of nodes.
            # Test the geometry across groups, in addition to checking each paragraph.
            if features(a)["tikz_geometry"] != features(b)["tikz_geometry"]:
                errors.append([name, "multi-paragraph TikZ geometry"])
            counts["tikz_geometry"] = len(TIKZ.findall(a))
        totals.update(counts)
        files[name] = dict(target=target, source_sha256=ah, translation_sha256=bh, counts=counts)
    for what, defined, used in (("labels", labels, refs), ("bibliography", keys, cited)):
        if missing := sorted(used - set(defined)):
            errors.append(["undefined", what, missing])
        if duplicates := sorted(k for k, n in Counter(defined).items() if n > 1):
            errors.append(["duplicate", what, duplicates])
    if bibtex:
        files[bibfile] = dict(source_sha256=bibhash, entries=len(dbkeys))
        missing = sorted(set(keys) - set(dbkeys))
        if missing:
            errors.append(["BibTeX keys not found in references.bib", missing])
        if unused := sorted(set(keys) - cited):
            errors.append(["uncited BibTeX entries", unused])
    if mismatch := included ^ ((zh - {"main.tex"}) | set(pending)):
        errors.append(["input inventory", sorted(mismatch)])
    return dict(ok=not errors, scope=("Draft modules only" if pending else "Parallel TeX structure only, not semantic or mathematical verification"),
                files=files, counts=totals, errors=errors)


if __name__ == "__main__":
    try:
        report = compare(*map(Path, sys.argv[1:]))
    except (OSError, ValueError, TypeError) as exc:
        report = dict(ok=False, errors=[str(exc)])
    print(json.dumps(report, indent=2))
    sys.exit(0 if report["ok"] else 1)
