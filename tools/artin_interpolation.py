# 0757. The original, including ungrouped statements and the single TikZ diagram,
# remains subject to the general per-paragraph checks in structure.py.
import re

SOURCE_MACRO = "\\newcommand{\\inConstruction}[2]{\\href{../Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/paper.pdf\\##1.#2}{#2}}"
CHINESE_MACRO = "\\newcommand{\\inConstruction}[2]{\\href{https://raw.githubusercontent.com/openai/math/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/paper.pdf\\#nameddest=#1.#2}{#2}}"

PREDICATES = {
    "\\mathrm{unramified\\ in}\\ K": "\\text{ 在 } K \\text{ 中不分歧}",
    "\\text{new sensors}": "\\text{新传感器}",
    "v\\ \\mathrm{finite}": "v\\ \\text{有限}",
    "\\text{inputs}": "\\text{输入}",
    "\\text{gain in $\\Delta_v$ from the $p$-digits at step $i$}": "\\text{$\\Delta_v$ 中来自 $p$ 进数位的第 $i$ 步增量}",
    "\\text{if }": "\\text{若 }",
    "\\text{otherwise}": "\\text{其余情形}",
    "\\text{for each }": "\\text{对每个 }",
    "\\text{for some }u\\text{ with }": "\\text{对某个 }u\\text{ 成立，其中 }",
    "{interval in $E$}": "{$E$ 中的区间}"
}
LOCATORS = {
    "Chapter~VII, 10.4 and 12.3": "第~VII~章，10.4 与 12.3",
    "discussion following Satz~3": "定理~3 之后的讨论",
    "Part~I": "第~I~部分",
    "Theorem~1.1 and Corollary~1.2": "定理~1.1 与推论~1.2",
    "Definition~\\inConstruction{theorem}{2.3}": "定义~\\inConstruction{theorem}{2.3}",
    "Theorem~\\inConstruction{theorem}{10.4}": "定理~\\inConstruction{theorem}{10.4}",
    "Lemmas~\\inConstruction{theorem}{11.16} and~\\inConstruction{theorem}{12.12}": "引理~\\inConstruction{theorem}{11.16} 与~\\inConstruction{theorem}{12.12}",
    "Lemma~\\inConstruction{theorem}{11.9} and Section~\\inConstruction{section}{12}": "引理~\\inConstruction{theorem}{11.9} 与第~\\inConstruction{section}{12}~节",
    "Theorem~\\inConstruction{theorem}{5.13}": "定理~\\inConstruction{theorem}{5.13}",
    "Section~3.6.11": "第~3.6.11~节",
    "Lemma~7.1": "引理~7.1",
    "original ART~3, Definition~3.3.1": "原版 ART~3，定义~3.3.1",
    "argument leading to Theorem~3.3 and Theorems~3.3--3.5": "导出定理~3.3 的论证及定理~3.3--3.5",
    "Theorems~4.1 and~4.6": "定理~4.1 与~4.6",
    "Theorem~A": "定理~A",
    "Theorem~0.3": "定理~0.3",
    "Corollary~10.2(ii)": "推论~10.2(ii)",
    "Chapter~VII, Proposition~10.4(iv)": "第~VII~章，命题~10.4(iv)",
    "Chapter~VII, 11.7(iii), 11.11 and 12.2--12.3": "第~VII~章，11.7(iii)、11.11 与 12.2--12.3",
    "Section~10.5": "第~10.5~节",
    "Chapter~VII, Theorem~10.3": "第~VII~章，定理~10.3",
    "Chapter~VII, 10.6 and the following remark, 11.10 and 12.5": "第~VII~章，10.6 及其后的注、11.10 与 12.5",
    "1917, \\S4, pp.~315--316": "1917 年，第~4~节，第~315--316~页",
    "Zweite~Mitteilung, \\S6, (44)--(45), pp.~33--35": "第二篇通讯，第~6~节，式 (44)--(45)，第~33--35~页",
    "Sections~4.4--4.5": "第~4.4--4.5~节",
    "Chapter~VII, Theorem~5.9, Corollary~8.6 and Theorem~12.6": "第~VII~章，定理~5.9、推论~8.6 与定理~12.6",
    "Section~2B, p.~1141": "第~2B~节，第~1141~页",
    "p.~176, Exercise~4 and pp.~192--193": "第~176~页习题~4 及第~192--193~页",
    "Sections~13--16": "第~13--16~节",
    "Theorem~2.1": "定理~2.1",
    "Proposition~2.3": "命题~2.3",
    "original ART~4, Proposition~4.1.1": "原版 ART~4，命题~4.1.1",
    "Section~6.2, Proposition~11": "第~6.2~节，命题~11",
    "Section~2, pp.~871--872": "第~2~节，第~871--872~页",
    "preprint, (2.4)": "预印本，式 (2.4)",
    "proof of Theorem~3, (20)--(21), pp.~144--145": "定理~3 的证明，式 (20)--(21)，第~144--145~页",
    "preprint, (2.6)": "预印本，式 (2.6)",
    "original ART~2, Definition~2.1.1 and Theorem~2.3.1": "原版 ART~2，定义~2.1.1 与定理~2.3.1",
    "Example~3.134, p.~268": "例~3.134，第~268~页",
    "pp.~269--271": "第~269--271~页",
    "Section~3.6.11, p.~271": "第~3.6.11~节，第~271~页",
    "Section~3.4.1": "第~3.4.1~节",
    "Definition~3.1": "定义~3.1",
    "Definitions~3.7--3.8": "定义~3.7--3.8",
    "Theorem~3.5": "定理~3.5",
    "Definition~3.9": "定义~3.9",
    "Sections~7.1, 7.5, 11.1--11.2 and~12.1": "第~7.1、7.5、11.1--11.2 与~12.1~节",
    "Theorem~3.5(2)": "定理~3.5(2)",
    "Example~3.10": "例~3.10",
    "Definitions~3.16--3.18": "定义~3.16--3.18",
    "Definitions~3.21 and~3.111--3.112": "定义~3.21 与~3.111--3.112",
    "Section~3.4.9.1": "第~3.4.9.1~节",
    "Definitions~3.66--3.67 and~3.125--3.126": "定义~3.66--3.67 与~3.125--3.126",
    "Section~3.4.9.2": "第~3.4.9.2~节",
    "Section~3.4.16": "第~3.4.16~节",
    "Sections~3.4.26--3.4.27": "第~3.4.26--3.4.27~节",
    "Definition~3.19 and Section~3.4.18.1": "定义~3.19 与第~3.4.18.1~节",
    "Sections~3.4.18.2 and~3.4.19": "第~3.4.18.2 与~3.4.19~节",
    "Section~3.4.18.4": "第~3.4.18.4~节",
    "Section~3.2.2.1, pp.~143--144": "第~3.2.2.1~节，第~143--144~页",
    "Section~3.3.8": "第~3.3.8~节",
    "Theorem~3.5, Definitions~3.9 and~3.22, p.~124 and Sections~3.6.7 and~3.6.17": "定理~3.5，定义~3.9 与~3.22，第~124~页及第~3.6.7 与~3.6.17~节",
    "Section~3.6.7, item~4": "第~3.6.7~节第~4~项",
    "Section~3.5.2": "第~3.5.2~节",
    "Definition~3.87(1) and Section~3.4.25, p.~212": "定义~3.87(1) 与第~3.4.25~节，第~212~页",
    "Section~3.6.17": "第~3.6.17~节",
    "p.~267": "第~267~页",
    "Lemma~3.130, p.~264": "引理~3.130，第~264~页",
    "Sections~3.4.9.2, 3.6.11 and~3.6.17": "第~3.4.9.2、3.6.11 与~3.6.17~节",
    "Section~3.4.26": "第~3.4.26~节",
    "Section~3.4.26.1": "第~3.4.26.1~节",
    "Section~3.6.8": "第~3.6.8~节",
    "Section~3.4.27": "第~3.4.27~节",
    "Sections~3.4.18.1--3.4.18.2 and~3.4.18.4": "第~3.4.18.1--3.4.18.2 与~3.4.18.4~节",
    "Sections~3.4.30--3.4.31": "第~3.4.30--3.4.31~节",
    "Section~3.4.9.3": "第~3.4.9.3~节",
    "Sections~3.4.9.2 and~3.4.16": "第~3.4.9.2 与~3.4.16~节",
    "Definition~3.98 and Section~3.4.31": "定义~3.98 与第~3.4.31~节",
    "Section~3.4.31": "第~3.4.31~节",
    "Section~3.4.30": "第~3.4.30~节",
    "p.~271": "第~271~页",
    "Vol.~II, \\S243, Satz~63, pp.~880--881": "第~II~卷，第~243~节，定理~63，第~880--881~页",
    "Definition~3.135 and pp.~272--273": "定义~3.135 及第~272--273~页",
    "proof of Theorem~12.5": "定理~12.5 的证明",
    "\\S\\S39, 41, 43--44, pp.~30--33": "第~39、41、43--44~节，第~30--33~页",
    "original ART~1, Problem~1.4.3 and ART~3, p.~1": "原版 ART~1，问题~1.4.3 及 ART~3，第~1~页",
    "proofs of Corollary~9.1 and Theorem~12.6": "推论~9.1 与定理~12.6 的证明",
    "pp.~1--2 and~19": "第~1--2 页及第~19~页",
    "Theorem~1.1, (1.2)": "定理~1.1，式 (1.2)",
    "pp.~70--71": "第~70--71~页",
    "p.~132, (44) and the following calculation": "第~132~页，式 (44) 及其后的计算",
    "Theorem~13.1 and Corollary~13.11": "定理~13.1 与推论~13.11",
    "discussion preceding Lemma~22.1 and Lemma~32.3": "引理~22.1 之前的讨论及引理~32.3",
    "(4.6)--(4.7)": "式 (4.6)--(4.7)",
    "p.~437, after (4.15)": "第~437~页，式 (4.15) 之后",
    "proof of Lemma~4.2, (4.14)--(4.15) and proof of Proposition~6.5": "引理~4.2 的证明、式 (4.14)--(4.15) 及命题~6.5 的证明",
    "Sections~3--4": "第~3--4~节",
    "Theorem~3.1, Proposition~3.3 and (3.9)--(3.13)": "定理~3.1、命题~3.3 及式 (3.9)--(3.13)",
    "Section~3.2 and (3.5)--(3.7)": "第~3.2~节及式 (3.5)--(3.7)",
    "(3.12)": "式 (3.12)",
    "proof of Proposition~3.3, p.~426": "命题~3.3 的证明，第~426~页",
    "preprint, Proposition~2": "预印本，命题~2",
    "pp.~421--422": "第~421--422~页",
    "(3.4)": "式 (3.4)",
    "proof of Proposition~6.1, pp.~447--448": "命题~6.1 的证明，第~447--448~页",
    "Sections~6.2 and~6.5": "第~6.2 与~6.5~节",
    "(4.1)--(4.3)": "式 (4.1)--(4.3)",
    "(4.13)--(4.15)": "式 (4.13)--(4.15)"
}

WRAPPER = r"""\makeatletter
\begingroup
\let\uppercasenonmath\@gobble
\maketitle
\markboth{\shorttitle}{\shorttitle}
\endgroup
\makeatother"""
SECOND = "同条第二题译名《一类新的 zeta 函数及其与素数分布的关系》（第一、第二篇通讯）。"
CITE = re.compile(r"\\cite\[([^]]+)\](?=\{)")
EVENT = re.compile(
    r"\\begin\{(equation\*?|align\*?|gather\*?|multline\*?|tikzpicture)\}.*?\\end\{\1\}"
    r"|\\\[.*?\\\]|(?<!\\)\$.*?(?<!\\)\$|\\\(.*?\\\)"
    r"|\\(?:ref|eqref|label|pageref|cite)(?:\[[^]]*\])?\{[^{}]+\}"
    r"|\\(?:begin|end)\{[^}]+\}|\\(?:section|subsection|paragraph|caption|tableofcontents|qed|par)\b",
    re.S,
)


def translate_markers(src):
    def locator(m):
        key = " ".join(m[1].split())
        if key not in LOCATORS:
            raise ValueError("Unreviewed citation in Artin interpolation")
        return r"\cite[" + LOCATORS[key] + "]"
    for en, zh in PREDICATES.items():
        src = src.replace(en, zh)
    return CITE.sub(locator, src)


def event_rows(s):
    """Test the order of formulas relative to references, labels and environments."""
    return [[tuple(re.findall(r"\\[A-Za-z]+|\\.|[^\s]", m[0]))
             for m in EVENT.finditer(block)] for block in re.split(r"\n\s*\n", s.strip())]


def prepare(pa, a, pb, b):
    for header, macro in ((pa, SOURCE_MACRO), (pb, CHINESE_MACRO)):
        if header.count(macro) != 1 or header.count(r"\date{}") != 1:
            raise ValueError("Artin companion link or empty article date changed")
        if header.count(r"\author{OpenAI}") != 1:
            raise ValueError("Artin author changed")
    if r"\title{Artin 全纯性与正插值}" not in pb:
        raise ValueError("Missing Artin interpolation title")
    if re.findall(r"^\\renewcommand\{\\(?:Re|Im)\}.*$", pa, re.M) != re.findall(
            r"^\\renewcommand\{\\(?:Re|Im)\}.*$", pb, re.M):
        raise ValueError("Artin real or imaginary part declaration changed")
    pa = pa.replace(SOURCE_MACRO, CHINESE_MACRO)
    if a.count(WRAPPER) != 1 or b.count(r"\maketitle") != 1:
        raise ValueError("Artin title wrapper changed")
    a = a.replace(WRAPPER, "").replace(
        "\\pdfbookmark[1]{Title and abstract}{cover}\n\n",
        "\\pdfbookmark[1]{题名与摘要}{cover}\n\\maketitle\n")
    en_headings = ("Companion papers", "Other references")
    for en, zh in zip(en_headings, ("配套论文", "其他参考文献")):
        if b.count(r"\textit{" + zh + "}") != 1:
            raise ValueError("Artin bibliography heading changed")
        a = a.replace(r"\textit{" + en + "}", r"\textit{" + zh + "}")
    if b.count(SECOND) != 1 or (SECOND + "\n" + r"\bibitem{Heilbronn}") not in b:
        raise ValueError("Hecke's second title missing")
    b = b.replace(SECOND + "\n", "")
    toc = "\\Needspace{9\\baselineskip}\n\\phantomsection\n\\addcontentsline{toc}{section}{参考文献}\n"
    if b.count(toc + r"\begin{thebibliography}") != 1:
        raise ValueError("Artin bibliography contents link missing")
    b = b.replace(toc, "").replace("》。\n" + r"\par\addvspace{.6\baselineskip}",
                                  "》。\n\n" + r"\par\addvspace{.6\baselineskip}")
    a = translate_markers(a)
    begin = r"\begin{thebibliography}"
    a1, b1 = a.split(begin)[0], b.split(begin)[0]
    x1, x2 = event_rows(a1), event_rows(b1)
    if x1 != x2:
        i = next((i for i, (x, y) in enumerate(zip(x1, x2), 1) if x != y),
                 min(len(x1), len(x2)) + 1)
        raise ValueError(f"Artin event order or content differs in paragraph {i}")
    return pa, a, pb, b
