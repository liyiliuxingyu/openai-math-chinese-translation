"""Structural checks for the 25 December edition of paper 0763."""
import re

from artin_interpolation import WRAPPER

COMPANIONS = {
    "\\newcommand{\\inArtin}[2]{\\href{../Artin-holomorphy-and-positive-interpolation-December-25-2026/paper.pdf\\##1.#2}{#2}}": "\\newcommand{\\inArtin}[2]{\\href{https://raw.githubusercontent.com/openai/math/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Artin-holomorphy-and-positive-interpolation-December-25-2026/paper.pdf\\#nameddest=#1.#2}{#2}}",
    "\\newcommand{\\inConstruction}[2]{\\href{../Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/paper.pdf\\##1.#2}{#2}}": "\\newcommand{\\inConstruction}[2]{\\href{https://raw.githubusercontent.com/openai/math/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/paper.pdf\\#nameddest=#1.#2}{#2}}",
    "\\newcommand{\\inElliptic}[2]{\\href{../The-strong-Birch-and-Swinnerton-Dyer-conjecture-for-elliptic-curves-over-Q-December-25-2026/paper.pdf\\##1.#2}{#2}}": "\\newcommand{\\inElliptic}[2]{\\href{https://raw.githubusercontent.com/openai/math/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-strong-Birch-and-Swinnerton-Dyer-conjecture-for-elliptic-curves-over-Q-December-25-2026/paper.pdf\\#nameddest=#1.#2}{#2}}",
    "\\newcommand{\\inLFunctions}[2]{\\href{../Synthetic-arithmetic-cohomology-IV-L-functions-of-abelian-varieties-December-25-2026/paper.pdf\\##1.#2}{#2}}": "\\newcommand{\\inLFunctions}[2]{\\href{https://raw.githubusercontent.com/openai/math/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-IV-L-functions-of-abelian-varieties-December-25-2026/paper.pdf\\#nameddest=#1.#2}{#2}}"
}
PREDICATES = {
    "{\\rm good}": "\\text{为好素位}",
    "\\text{ good}": "\\text{ 为好素位}",
    "\\text{in local }": "\\text{在局部 }",
    "\\text{ harmonic}": "\\text{ 为调和函数}",
    "\\text{ideal}": "\\text{理想}",
    "\\text{generator}": "\\text{生成元}",
    "\\text{use}": "\\text{用途}",
    "\\text{digits at the chosen place}": "\\text{所选素位处的数位}",
    "\\text{extra digits at each place}": "\\text{每个素位处的额外数位}",
    "\\text{precision for translations}": "\\text{平移所用的精度}",
    "\\text{thickness}": "\\text{厚度}",
    "\\text{mass of the cell profile}": "\\text{胞腔轮廓函数的质量}",
    "\\text{source }": "\\text{源点 }",
    "\\text{sink }": "\\text{汇点 }",
    "\\text{at a source}": "\\text{在源点处}",
    "\\text{at a sink}": "\\text{在汇点处}",
    "\\text{Initial}": "\\text{初始}",
    "\\text{Final}": "\\text{最终}",
    "\\text{inside each cell}": "\\text{在每个胞腔内部}",
    "\\text{for rows of the first group}": "\\text{对第一组中的行}",
    "\\text{for rows of the second group}": "\\text{对第二组中的行}",
    "\\text{odd}": "\\text{为奇数}",
    "\\text{CM type}": "\\text{复乘型}",
    "\\text{Tensor}": "\\text{张量}",
    "\\text{Normalized trace }": "\\text{归一化迹 }",
    "\\text{Galois module }": "\\text{Galois 模 }",
    "\\text{size at }j": "j\\text{ 处的大小}",
    "\\text{at }Y": "\\text{在 }Y\\text{ 处}",
    "\\text{at }Z": "\\text{在 }Z\\text{ 处}",
    "e\\text{ incident to }z": "e\\text{ 与 }z\\text{ 关联}",
    "\\text{the value of \\eqref{eq:projector-trace}}": "\\text{为式 \\eqref{eq:projector-trace} 的值}",
    "Error bound\\\\": "误差界\\\\",
    "Near  &": "近图  &",
    "Far   &": "远图   &",
    "{First layer}": "{第一层}",
    "{Second layer}": "{第二层}",
    "Side & Coset &": "侧 & 陪集 &",
    " & Fiber number\\\\": " & 纤维编号\\\\",
    "Initial observations\\\\near graph": "初始观测\\\\近图",
    "Changed observations\\\\near graph": "更改后的观测\\\\近图",
    "Initial observations\\\\far graph": "初始观测\\\\远图",
    "Changed observations\\\\far graph": "更改后的观测\\\\远图",
    "fixed positive energy drop": "能量下降固定正量",
    "$o(1)$ energy change": "$o(1)$ 的能量变化",
    "The same source readings at either scale\\\\have energies differing by $o(1)$ (\\Cref{rg:readings}).": "同一源点读数在两种尺度上\\\\所得能量相差 $o(1)$（\\Cref{rg:readings}）。",
    "Expected number observed through position $j$": "截至位置 $j$ 的观测数的期望",
    "Circle classes and their traces": "圆群的共轭类及其迹",
    "Density of the trace": "迹的密度函数",
    "{circle};": "{圆群};",
    "\\text{line $0$ on surface $1$}": "\\text{曲面 $1$ 上的直线 $0$}",
    "\\text{line $0$ on surface $2$}": "\\text{曲面 $2$ 上的直线 $0$}",
    "\\text{line $1$ on surface $3$}": "\\text{曲面 $3$ 上的直线 $1$}",
    "\\text{line $2$ on surface $3$}": "\\text{曲面 $3$ 上的直线 $2$}"
}
LOCATORS = {
    "Theorems~\\inLFunctions{theorem}{1.2} and~\\inLFunctions{theorem}{1.3}": "定理~\\inLFunctions{theorem}{1.2} 和~\\inLFunctions{theorem}{1.3}",
    "p.~7": "第~7~页",
    "pp.~79--80, (A)": "第~79--80~页，(A)",
    "Section~1, Conjectures~(A) and~(B)": "第~1~节，猜想~(A) 和~(B)",
    "Theorem~1.1": "定理~1.1",
    "p.~95, after Problem (a)": "第~95~页，问题 (a) 之后",
    "p.~420": "第~420~页",
    "proof of Theorem~\\inElliptic{theorem}{1.8}": "定理~\\inElliptic{theorem}{1.8} 的证明",
    "Section~2, p.~422": "第~2~节，第~422~页",
    "remark after Proposition~3": "命题~3 之后的注",
    "Chapter~I, Proposition~10.20 and Chapter~II, Theorem~1.1": "第~I~章命题~10.20 与第~II~章定理~1.1",
    "Theorem~\\inLFunctions{theorem}{1.2}": "定理~\\inLFunctions{theorem}{1.2}",
    "Theorem~\\inLFunctions{theorem}{1.3}": "定理~\\inLFunctions{theorem}{1.3}",
    "Corollary~\\inLFunctions{theorem}{3.1}": "推论~\\inLFunctions{theorem}{3.1}",
    "Theorem~\\inElliptic{theorem}{1.1}": "定理~\\inElliptic{theorem}{1.1}",
    "Corollary~\\inLFunctions{theorem}{3.2}": "推论~\\inLFunctions{theorem}{3.2}",
    "Section~\\inLFunctions{subsection}{2.2}": "第~\\inLFunctions{subsection}{2.2}~节",
    "Propositions~2, 4 and~5 and proof of Theorem~1": "命题~2、4 和~5 以及定理~1 的证明",
    "Theorem~2": "定理~2",
    "Corollary~\\inLFunctions{theorem}{32.6}": "推论~\\inLFunctions{theorem}{32.6}",
    "(0.3), (1.1)--(1.3)": "(0.3), (1.1)--(1.3)",
    "Theorem~\\inElliptic{theorem}{1.4}": "定理~\\inElliptic{theorem}{1.4}",
    "Lemma~\\inLFunctions{theorem}{7.2}": "引理~\\inLFunctions{theorem}{7.2}",
    "Corollary~\\inLFunctions{theorem}{11.3}": "推论~\\inLFunctions{theorem}{11.3}",
    "Theorem~\\inArtin{thm}{1.1}": "定理~\\inArtin{thm}{1.1}",
    "Proposition~\\inConstruction{theorem}{19.6}": "命题~\\inConstruction{theorem}{19.6}",
    "Sections~\\inConstruction{section}{31}--\\inConstruction{section}{32}": "第~\\inConstruction{section}{31}--\\inConstruction{section}{32}~节",
    "p.~23": "第~23~页",
    "Conjecture~2, p.~16": "猜想~2，第~16~页",
    "Theorem~1.4": "定理~1.4",
    "pp.~112--113": "第~112--113~页",
    "Section~1": "第~1~节",
    "pp.~18--19": "第~18--19~页",
    "Section~1.1": "第~1.1~节",
    "Propositions~1 and~2, Corollary~4": "命题~1 和~2，推论~4",
    "p.~507": "第~507~页",
    "Théorème~1.6": "定理~1.6",
    "Section~4, Conjecture~$C_9$": "第~4~节，猜想~$C_9$",
    "Theorem~9.3.1": "定理~9.3.1",
    "Theorem~9.2": "定理~9.2",
    "Theorem~5.5.2": "定理~5.5.2",
    "Corollaries~8.8 and~8.9": "推论~8.8 和~8.9",
    "Corollaries~7.1.13 and~7.1.14": "推论~7.1.13 和~7.1.14",
    "Theorems~1.1 and~1.3": "定理~1.1 和~1.3",
    "Proposition~4.1": "命题~4.1",
    "(2.3)": "(2.3)",
    "Conjecture~2.4 and Proposition~2.5": "猜想~2.4 和 命题~2.5",
    "Theorem~4.41": "定理~4.41",
    "Lemma~5.1": "引理~5.1",
    "Corollary~5.10": "推论~5.10",
    "Erratum to Remark~2": "注~2 的勘误",
    "Section~7.4, proof of Theorem~5, $(*)$": "第~7.4~节，定理~5 的证明，$(*)$",
    "Proposition~2.2.5": "命题~2.2.5",
    "Corollary~1.6": "推论~1.6",
    "Proposition~3.5 and Corollary~3.5.2": "命题~3.5 和 推论~3.5.2",
    "Theorem~3.6": "定理~3.6",
    "proof of Theorem~1.1(ii)": "定理~1.1(ii) 的证明",
    "preprint, proof of Proposition~2.8.1": "预印本，命题~2.8.1 的证明",
    "Proposition~3.5": "命题~3.5",
    "Section~1.2": "第~1.2~节",
    "Corollary~32.20": "推论~32.20",
    "(32.14)": "(32.14)",
    "Definition~1.1": "定义~1.1",
    "Proposition~11.14": "命题~11.14",
    "Proposition~19.6": "命题~19.6",
    "Section~29": "第~29~节",
    "Section~15.1": "第~15.1~节",
    "Definition~5.2": "定义~5.2",
    "Section~32": "第~32~节",
    "Definition~15.8": "定义~15.8",
    "Theorem~15.12(1)": "定理~15.12(1)",
    "Section~27": "第~27~节",
    "(31.3)": "(31.3)",
    "Theorem~29.3": "定理~29.3",
    "Proposition~31.4": "命题~31.4",
    "Theorem~17.6": "定理~17.6",
    "Definition~15.7": "定义~15.7",
    "Section~15.4": "第~15.4~节",
    "Section~19": "第~19~节",
    "Definition~5.4": "定义~5.4",
    "Section~31": "第~31~节",
    "Theorem~31.5": "定理~31.5",
    "Corollary~5.5": "推论~5.5",
    "p.~56": "第~56~页",
    "pp.~252--253": "第~252--253~页",
    "Chapter~III, Section~6, Remark~1 after Proposition~13": "第~III~章第~6~节，命题~13 之后的注~1",
    "Theorem~32.3": "定理~32.3",
    "Theorem~32.17": "定理~32.17",
    "(31.6)": "(31.6)",
    "Theorem~30.2": "定理~30.2",
    "(31.5)": "(31.5)",
    "Theorem~5.13": "定理~5.13",
    "Theorem~27.6": "定理~27.6",
    "Equation~(31.5)": "式~(31.5)",
    "Corollary~30.6": "推论~30.6",
    "Definition~4.22": "定义~4.22",
    "Definition~3.5": "定义~3.5",
    "Proposition~3.9": "命题~3.9",
    "Proposition~2.12": "命题~2.12",
    "Equation~(7.15)": "式~(7.15)",
    "Lemma~5.9": "引理~5.9",
    "Example~28.6": "例~28.6",
    "Definitions~4.20, 4.22 and Proposition~4.23": "定义~4.20、4.22 和 命题~4.23",
    "Definition~4.20": "定义~4.20",
    "Section~4.11": "第~4.11~节",
    "Definitions~4.27, 4.28 and~4.33": "定义~4.27、4.28 和~4.33",
    "Theorem~5.29": "定理~5.29",
    "Theorem~4.41(3)": "定理~4.41(3)",
    "Lemma~6.101": "引理~6.101",
    "Definition~5.58 and Proposition~4.21": "定义~5.58 和 命题~4.21",
    "Proposition~4.23": "命题~4.23",
    "Lemma~D.2, (D1), p.~102": "引理~D.2，(D1)，第~102~页",
    "Theorem~3 and Appendix~3": "定理~3 和 附录~3",
    "proof of Proposition~4.21": "命题~4.21 的证明",
    "Lemma~3.12": "引理~3.12",
    "Section~3.3": "第~3.3~节",
    "Definition~3.1, (3.1)": "定义~3.1，式 (3.1)",
    "Theorem~1.3": "定理~1.3",
    "Korollar~1 after Satz~4": "定理~4 之后的推论~1",
    "Satz~3": "定理~3",
    "proof of Theorem~2(1)": "定理~2(1) 的证明",
    "Section~8.3.2": "第~8.3.2~节",
    "Section~8.3.3": "第~8.3.3~节",
    "Section~3": "第~3~节",
    "Proposition~2.9 and Theorem~2.11": "命题~2.9 和 定理~2.11",
    "Sections~8.2--8.3": "第~8.2--8.3~节",
    "Conjecture~2.3 and Definition~2.4": "猜想~2.3 和 定义~2.4",
    "Chapter~I, Appendix~A.2, Corollary to Theorem~2": "第~I~章附录~A.2，定理~2 的推论",
    "Theorem~1.2": "定理~1.2",
    "Section~8.2.2": "第~8.2.2~节",
    "Sections~2.1--2.2": "第~2.1--2.2~节",
    "(1.8)": "(1.8)",
    "Theorem~0.1": "定理~0.1",
    "Theorem~3.2(i)": "定理~3.2(i)",
    "v1, p.~25": "第 1 版，第~25~页",
    "v1, pp.~25--26": "第 1 版，第~25--26~页",
    "Section~2, Example~2.11": "第~2~节，例~2.11",
    "Corollary~2.3": "推论~2.3",
    "proof of Theorem~5.5.2": "定理~5.5.2 的证明",
    "pp.~4--5, 8--9": "第~4--5、8--9~页",
    "Section~2.1": "第~2.1~节",
    "Theorem~2.1.1, its proof and the end of Section~5.1": "定理~2.1.1、该定理的证明和第~5.1~节末尾",
    "Theorems~1.1 and~1.2": "定理~1.1 和~1.2",
    "Theorem~2.1.1(4)": "定理~2.1.1(4)",
    "Lemma~5.3.1(3)": "引理~5.3.1(3)",
    "Proposition~4.2": "命题~4.2",
    "Theorem~(2.7)": "定理~(2.7)",
    "Lecture~8 and Theorems~9.1 and~9.2": "第~8~讲以及定理~9.1 和~9.2",
    "Theorem~5.5.2 and its proof": "定理~5.5.2 及其证明",
    "Theorem~1.7": "定理~1.7",
    "(2.2)--(2.3)": "(2.2)--(2.3)",
    "Section~8.7": "第~8.7~节",
    "p.~267": "第~267~页",
    "Theorem~1.4(i)": "定理~1.4(i)",
    "Proposition~5.3.2": "命题~5.3.2",
    "Theorem~9.3": "定理~9.3",
    "Theorem~2.1": "定理~2.1",
    "Corollary~2.2(2)": "推论~2.2(2)",
    "Section~3.3.3": "第~3.3.3~节",
    "Theorem~7.7, (7.7)--(7.9)": "定理~7.7，式 (7.7)--(7.9)",
    "Theorem~A, $n=m+1$": "定理~A，$n=m+1$",
    "Theorem~A": "定理~A",
    "Theorems~3 and~5 and the final remark of Section~3.7": "定理~3 和~5 以及第~3.7~节的最后一个注",
    "Theorems~9.1--9.2": "定理~9.1--9.2",
    "pp.~21--23": "第~21--23~页",
    "Exposé~XVII, Théorèmes~5.2.6 and~5.3.6": "第~XVII~讲，定理~5.2.6 和~5.3.6",
    "end of (1.1.1) and (1.1.3)--(1.1.5)": "(1.1.1) 末尾与 (1.1.3)--(1.1.5)",
    "Equation~(1.4.5.1)": "式~(1.4.5.1)",
    "Théorème~3.3.1 and Corollaire~3.3.4": "定理~3.3.1 和 推论~3.3.4",
    "Exposé~XVIII, Théorème~3.2.5": "第~XVIII~讲，定理~3.2.5",
    "Theorem~1.5(1)": "定理~1.5(1)",
    "Theorem~2.11 and Corollary~2.14": "定理~2.11 和 推论~2.14",
    "Theorem~3.1": "定理~3.1",
    "preprint, pp.~9--10": "预印本，第~9--10~页",
    "Remark~9.20": "注~9.20",
    "proof of Theorem~$1'$, Lemmas~5--7": "定理~$1'$ 的证明，引理~5--7",
    "Definition~2.1 and Theorem~2.2": "定义~2.1 和 定理~2.2",
    "Theorem~1.8": "定理~1.8",
    "Theorems~1.1, 1.2 and~1.4": "定理~1.1、1.2 和~1.4",
    "Conjecture~2.14": "猜想~2.14",
    "(1), Propositions~1 and~2, Corollary~4": "(1)，命题~1 和~2，推论~4",
    "proof of Theorem~3.4": "定理~3.4 的证明",
    "Remark~5": "注~5",
    "Chapter~I, Section~14": "第~I~章第~14~节",
    "Chapter~I, Proposition~14.2": "第~I~章命题~14.2",
    "p.~807": "第~807~页",
    "Theorem~8.1": "定理~8.1",
    "Corollary~1.9": "推论~1.9"
}
CITE = re.compile(r"\\cite\[([^]]+)\](?=\{)")
EVENT = re.compile(
    r"\\begin\{(equation\*?|align\*?|gather\*?|multline\*?|tikzpicture|tabular\*?)\}.*?\\end\{\1\}"
    r"|\\\[.*?\\\]|(?<!\\)\$.*?(?<!\\)\$|\\\(.*?\\\)"
    r"|\\Crefrange\{[^{}]*\}\{[^{}]*\}|\\hyperref\[[^]]+\]"
    r"|\\(?:ref|Cref|cref|eqref|label|pageref|cite)(?:\[[^]]*\])?\{[^{}]+\}"
    r"|\\(?:addtocounter|setcounter)\{[^{}]+\}\{[^{}]+\}"
    r"|\\(?:stepcounter|refstepcounter|begin|end)\{[^}]+\}"
    r"|\\(?:section|subsection|subsubsection|paragraph|caption|tableofcontents|qed|item|footnote|par)\b",
    re.S,
)


def translate_markers(src):
    def locator(match):
        key = " ".join(match[1].split())
        if key not in LOCATORS:
            raise ValueError(f"Unreviewed reference locator in 0763: {key}")
        return r"\cite[" + LOCATORS[key] + "]"
    for en, zh in PREDICATES.items():
        src = src.replace(en, zh)
    return CITE.sub(locator, src)


def event_rows(src):
    """Compare all formula tokens in order with the surrounding references and counters."""
    return [[tuple(re.findall(r"\\[A-Za-z]+|\\.|[^\s]", m[0])) for m in EVENT.finditer(block)]
            for block in re.split(r"\n\s*\n", src.strip())]


def figure_tokens(src):
    """Include the interiors of multi-paragraph TikZ drawings in full."""
    drawings = re.findall(r"\\begin\{tikzpicture\}.*?\\end\{tikzpicture\}", src, re.S)
    return [tuple(re.findall(r"\\[A-Za-z]+|\\.|[^\s]", x)) for x in drawings]


def prepare(pa, a, pb, b):
    for en, zh in COMPANIONS.items():
        if pa.count(en) != 1 or pb.count(zh) != 1:
            raise ValueError("Companion URL or named destination rule changed")
        pa = pa.replace(en, zh)
    for header in pa, pb:
        if header.count(r"\date{}") != 1 or header.count(r"\author{OpenAI}") != 1:
            raise ValueError("0763 author or empty date changed")
    if r"\title{数域上阿贝尔簇的 Birch–Swinnerton-Dyer 猜想}" not in pb:
        raise ValueError("0763 title changed")
    for m in (r"\\Declare(?:MathSymbol|SymbolFont|FontShape|FontFamily).*\{(?:shasymbols|shacyr)\}.*",
              r"\\DeclareMathSymbol\{\\Sha\}.*", r"\\SetSymbolFont\{shasymbols\}.*"):
        if re.findall(m, pa) != re.findall(m, pb):
            raise ValueError("0763 Sha declaration changed")
    for declaration in (
            r"\newcommand{\zhrefname}[2]{\crefname{#1}{#2}{#2}\Crefname{#1}{#2}{#2}}",
            "\\newcommand{\\reservehead}[1]{\n  \\BeforeBeginEnvironment{#1}{\\Needspace{3.5\\baselineskip}}}"):
        if pb.count(declaration) != 1:
            raise ValueError("0763 Chinese reference / page layout macro changed")
        pb = pb.replace(declaration, "")
    if a.count(WRAPPER) != 1 or b.count(r"\maketitle") != 1:
        raise ValueError("0763 title wrapper changed")
    a = a.replace(WRAPPER, "").replace(
        "\\pdfbookmark[1]{Title and abstract}{cover}\n",
        "\\pdfbookmark[1]{题名与摘要}{cover}\n\\maketitle\n")
    a = a.replace(r"\section*{Introduction}", r"\pdfbookmark[1]{引言}{introduction}\section*{引言}")
    a = a.replace(r"\pdfbookmark[1]{Contents}{contents}", r"\pdfbookmark[1]{目录}{contents}")
    if not all(b.count(x) == 1 for x in (r"\pdfbookmark[1]{引言}{introduction}\section*{引言}",
                                          r"\pdfbookmark[1]{目录}{contents}", r"\pdfbookmark[1]{题名与摘要}{cover}")):
        raise ValueError("0763 opening bookmark missing")
    for en, zh in (("Companion papers", "配套论文"), ("Other references", "其他参考文献")):
        if b.count(r"\textit{" + zh + "}") != 1:
            raise ValueError("0763 bibliography heading changed")
        a = a.replace(r"\textit{" + en + "}", r"\textit{" + zh + "}")
    toc = "\\phantomsection\n\\addcontentsline{toc}{section}{参考文献}\n"
    if b.count(toc + r"\begin{thebibliography}") != 1:
        raise ValueError("0763 bibliography contents target missing")
    b = b.replace(toc, "").replace(
        "\\par\n\\Needspace{14\\baselineskip}\n\n\\begin{thebibliography}",
        "\\par\\Needspace{14\\baselineskip}\n\\begin{thebibliography}")
    begin = r"\begin{thebibliography}"
    a = translate_markers(a)
    if figure_tokens(a) != figure_tokens(b):
        raise ValueError("0763 TikZ token mismatch")
    ea, eb = (event_rows(s.split(begin)[0]) for s in (a, b))
    if ea != eb:
        i = next((i for i, (x, y) in enumerate(zip(ea, eb), 1) if x != y),
                 min(len(ea), len(eb)) + 1)
        raise ValueError(f"0763 event mismatch in paragraph {i}")
    return pa, a, pb, b
