"""第 271 篇。核对引文定位、公式中的概率限定语及两种比较的参数。"""
import re

CITE = re.compile(r"(\\cite[tp]?)\[([^]]+)\]\{([^{}]+)\}")
TABULAR = re.compile(r"\\begin\{tabular\}(.*?)\\end\{tabular\}", re.S)

LOCATORS = {
    "Equations~(1.1)--(1.2), pp.~1--2": "式~(1.1)--(1.2)，第~1--2 页",
    "Equations~(1.1)--(1.2)": "式~(1.1)--(1.2)",
    "Lemma~3.6 and Equations~(13)--(18)": "引理~3.6 及式~(13)--(18)",
    "Section~12, Lemma~12.5": "第~12 节，引理~12.5",
    "Section~2.4, Proposition~4": "第~2.4 节，命题~4",
    "Section~3.1, Lemma~1": "第~3.1 节，引理~1",
    "Section~3.3": "第~3.3 节",
    "Section~7, Lemma~12": "第~7 节，引理~12",
    "Theorems~3 and~10": "定理~3 和~10",
    "Theorems~5 and~9; Example~2": "定理~5 和~9，例~2",
    "Theorem~1": "定理~1",
    "proof of Lemma~5.1, p.~236": "引理~5.1 的证明，第~236 页",
}

ANNOTATIONS = {
    r"\hbox{and}": r"\hbox{和}",
    r"\text{ independent of }": r"\text{ 独立于 }",
    r"\text{against}": r"\text{所用测度为}",
    r"\text{almost surely under the actual law}": r"\text{在实际分布下几乎必然成立}",
    r"\text{for \(F\)-almost every \(s\)}": r"\text{对 \(F\) 几乎处处的 \(s\) 成立}",
    r"\text{last label}": r"\text{最后一个标签}",
    r"\text{otherwise}": r"\text{其他情形}",
}
CELLS = {
    "Comparison": "比较方法",
    "Total rows": "总行数",
    "Actual rows": "实际行数",
    "Fresh rows": "新行数",
    "Moment": "矩阶数",
    "One level": "单层",
    "Two labels": "双标签",
}


def expected(src):
    def cite(match):
        note = " ".join(match[2].split())
        if note not in LOCATORS:
            raise ValueError(f"unknown row replacement locator {note}")
        return f"{match[1]}[{LOCATORS[note]}]{{{match[3]}}}"

    s = CITE.sub(cite, src)
    for en, zh in ANNOTATIONS.items():
        s = s.replace(en, zh)
    return s


def compare(src, zh):
    s = expected(src)
    if CITE.findall(s) != CITE.findall(zh):
        raise ValueError("row replacement citation locator or key differs")
    for phrase in ANNOTATIONS.values():
        if s.count(phrase) != zh.count(phrase):
            raise ValueError(f"row replacement annotation changed {phrase}")

    def clean(t):
        return "".join(t.split())

    def table(t):
        t = " ".join(t.split())
        for english, chinese in CELLS.items():
            t = t.replace(english, chinese)
        return clean(t)

    if list(map(table, TABULAR.findall(s))) != list(map(clean, TABULAR.findall(zh))):
        raise ValueError("row replacement comparison table differs")
    return s
