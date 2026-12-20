"""第 270 篇。检查引文定位、投影密度的条件和引言中的方法对照表。"""
import re

CITE = re.compile(r"(\\cite[tp]?)\[([^]]+)\]\{([^{}]+)\}")
TABULAR = re.compile(r"\\begin\{tabular\}(.*?)\\end\{tabular\}", re.S)

LOCATORS = {
    "Corollary~1.4.47, p.~110": "推论~1.4.47，第~110 页",
    "Corollary~1.4.47": "推论~1.4.47",
    "Introduction, p.~227": "引言，第~227 页",
    "Lemma~1, pp.~497--498": "引理~1，第~497--498 页",
    "Lemma~2.5": "引理~2.5",
    "Lemma~5.1, p.~236, and Theorem~5.4, p.~237": "第~236 页的引理~5.1 和第~237 页的定理~5.4",
    "Section~1, p.~2": "第~1 节，第~2 页",
    "Section~1.1": "第~1.1 节",
    "Section~1.3, Theorem~1.37, p.~29": "第~1.3 节，定理~1.37，第~29 页",
    "Section~2": "第~2 节",
    "Section~5.2, Theorem~5.20(b), pp.~98--99": "第~5.2 节，定理~5.20(b)，第~98--99 页",
    "Section~7, Lemma~12": "第~7 节，引理~12",
    "Theorems~3 and~10": "定理~3 和~10",
    "Theorem~1.6.19, pp.~146--147": "定理~1.6.19，第~146--147 页",
    "Theorem~1.6.19": "定理~1.6.19",
    "Theorem~1": "定理~1",
    "Theorem~211L": "定理~211L",
    "Theorem~243G(b)": "定理~243G(b)",
}

ANNOTATIONS = {
    r"\hbox{if}": r"\hbox{只要}",
    r"u\le v\text{ a.e. for some }v\in\mathcal C_K":
        r"\text{存在 }v\in\mathcal C_K\text{ 使得 }u\le v\text{ 几乎处处成立}",
    r"\text{ and }": r"\text{ 且 }",
    r"i\text{ at level }j": r"i\text{ 位于第 }j\text{ 层}",
    r"g_X(z)=0\text{ for }\norm z>1": r"\text{当 }\norm z>1\text{ 时 }g_X(z)=0",
    r"\text{success}": r"\text{成功}",
}
CELLS = {
    "Estimate": "估计",
    "Analytic guarantee": "分析结论",
    "Regression argument": "回归论证",
    "Integrated projection": "积分投影估计",
    "A density moment integrated over the frame and label space": "在标架空间和标签空间上积分的密度矩",
    "Backward local-mass propagation; stopping indices counted within each block":
        "反向传递局部质量界，在每个块内对停止序号计数",
    "Positive cap domination": "球冠测度的正控制",
    "An actual dominating sum of cap measures, with weighted radius cost":
        "给出起控制作用的球冠测度之和，计入加权半径代价",
    "Forward propagation of joint signal--state laws; one final sum over stopping indices":
        "正向传递信号与状态的联合分布，最后对停止序号求和一次",
    "Fixed-offset density": "固定偏移量处的密度",
    "One density version with a moment bound at every fixed affine offset":
        "给出一个密度版本，在每个固定仿射偏移量处都满足矩界",
    "Backward Riesz-potential propagation; global terminal tags and a logarithmic shell count":
        "反向传递 Riesz 势，使用全局终止标签和对数阶的壳层计数",
}


def expected(src):
    def cite(match):
        note = " ".join(match[2].split())
        if note not in LOCATORS:
            raise ValueError(f"unknown projection locator {note}")
        return f"{match[1]}[{LOCATORS[note]}]{{{match[3]}}}"

    s = CITE.sub(cite, src)
    for en, zh in ANNOTATIONS.items():
        s = s.replace(en, zh)
    return s


def compare(src, zh):
    s = expected(src)
    if CITE.findall(s) != CITE.findall(zh):
        raise ValueError("projection citation locator or key differs")
    for phrase in ANNOTATIONS.values():
        if s.count(phrase) != zh.count(phrase):
            raise ValueError(f"projection annotation changed {phrase}")

    def clean(t):
        return "".join(t.split())

    def table(t):
        t = " ".join(t.split())
        for english, chinese in CELLS.items():
            t = t.replace(english, chinese)
        return clean(t)

    if list(map(table, TABULAR.findall(s))) != list(map(clean, TABULAR.findall(zh))):
        raise ValueError("projection comparison table differs")
    return s

