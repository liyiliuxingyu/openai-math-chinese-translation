"""核对第 267 篇的文献定位、公式内文字与带标签的 TikZ 图。"""
import re

LOCATORS = {
    "Algorithm~1": "算法~1",
    "Corollary~2.11": "推论~2.11",
    "Exercise~1.4.26": "习题~1.4.26",
    "Lemmas~3.5 and~5.1, pp.~230--231 and~236": "引理~3.5 和~5.1，第~230--231、236 页",
    "Lemma~1, pp.~497--498": "引理~1，第~497--498 页",
    "Lemma~5.1 and Theorem~5.4": "引理~5.1 和定理~5.4",
    "Proposition~1.6.13": "命题~1.6.13",
    "Proposition~416E(b)": "命题~416E(b)",
    "Proposition~416I": "命题~416I",
    "Section~1.1": "第~1.1 节",
    "Section~1.1, Conjecture~1": "第~1.1 节，猜想~1",
    "Section~1.1, Equation~(2)": "第~1.1 节，式~(2)",
    "Section~2": "第~2 节",
    "Section~2, Definition~1": "第~2 节，定义~1",
    "Section~2.3": "第~2.3 节",
    "Section~241B(k)": "第~241B(k) 节",
    "Section~7, Lemma~12": "第~7 节，引理~12",
    "Theorem~1 and Remark~1.1": "定理~1 和注~1.1",
    "Theorem~1.6.19": "定理~1.6.19",
    "Theorem~2.3": "定理~2.3",
    "Theorem~244K": "定理~244K",
    "Theorem~6.27": "定理~6.27",
}
ANNOTATIONS = {
    r"\text{for every }": r"\text{对每个 }",
    r"\text{for every real }": r"\text{对每个实值函数 }",
    r"\text{if this limit exists and is finite}": r"\text{若此极限存在且有限}",
    r"\text{otherwise}": r"\text{其他情形}",
    r"\text{from }": r"\text{来自 }",
    r"\text{as }": r"\text{当 }",
}
FIGURES = {
    r"Future success at scale \(R\)": r"尺度为 \(R\) 的后续成功概率",
    "for every sphere center": "对球面上任一中心",
    r"\(z\) and \(r>0\)": r"\(z\) 和 \(r>0\)",
    "Restrict successful mass to": "将成功质量限制到",
    "Exact density from local mass": "由局部质量估计精确投影密度",
    "Exact ellipsoid support": "精确的椭球支集",
    r'H\"older restores': "Hölder 不等式恢复",
    " and costs": "，代价为",
    "The preceding state has local scale": "前一状态的局部尺度为",
}
CITE = re.compile(r"(\\cite[tp]?)\[([^]]+)\]\{([^{}]+)\}")
DRAWING = re.compile(r"\\begin\{tikzpicture\}.*?\\end\{tikzpicture\}", re.S)


def expected(src):
    def cite(m):
        note = " ".join(m[2].split())
        if note not in LOCATORS:
            raise ValueError(f"unreviewed regression locator {note}")
        return f"{m[1]}[{LOCATORS[note]}]{{{m[3]}}}"

    def figure(m):
        drawing = m[0]
        for en, zh in FIGURES.items():
            drawing = drawing.replace(en, zh)
        return drawing

    s = CITE.sub(cite, src)
    for en, zh in ANNOTATIONS.items():
        s = s.replace(en, zh)
    return DRAWING.sub(figure, s)


def compare(src, zh):
    s = expected(src)
    if CITE.findall(s) != CITE.findall(zh):
        raise ValueError("regression citation locator or key changed")
    for text in ANNOTATIONS.values():
        if s.count(text) != zh.count(text):
            raise ValueError(f"regression annotation changed {text}")
    if DRAWING.findall(s) != DRAWING.findall(zh):
        raise ValueError("regression drawing or label differs")
    return s
