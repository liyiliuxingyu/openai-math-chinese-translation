"""第 269 篇。依照原文核对引文定位、公式文字、图例和表中两组八种构造。"""
import re

CITE = re.compile(r"(\\cite[tp]?)\[([^]]+)\]\{([^{}]+)\}")
TABULAR = re.compile(r"\\begin\{tabular\}(.*?)\\end\{tabular\}", re.S)
FIGURE = re.compile(r"\\begin\{tikzpicture\}(.*?)\\end\{tikzpicture\}", re.S)
LOCATORS = {
    "Section~7, Lemma~12": "第~7 节，引理~12",
    "Theorem~3.3": "定理~3.3",
    "Theorem~3.1": "定理~3.1",
    "Equations~(1.1)--(1.2)": "式~(1.1)--(1.2)",
    "Section~3.3, Theorem~10": "第~3.3 节，定理~10",
    "Theorem~2.4.2": "定理~2.4.2",
    "Lemma~3.6 and Sections~3.3--3.4": "引理~3.6 和第~3.3--3.4 节",
    "Section~3.3": "第~3.3 节",
    "Section~3.3, Equations~(13)--(18)": "第~3.3 节，式~(13)--(18)",
    "Section~2.4.2, Theorem~2.4.2": "第~2.4.2 节，定理~2.4.2",
    "pp.~423 and 426--427": "第~423、426--427 页",
    "Section~V, Equation~(22), pp.~33--34": "第~V 节，式~(22)，第~33--34 页",
    "Section~5, Equation~(26) and Proposition~5.1": "第~5 节，式~(26) 和命题~5.1",
}
ANNOTATIONS = {
    r"\text{for every level-$(J+l)$ descendant $R$ of $Q$ and $l\ge0$}":
        r"\text{对第 $(J+l)$ 层的每个后代 $R$（祖先为 $Q$）及 $l\ge0$}",
    r"\text{for every depth-\((i+j)\) subcell }": r"\text{对每个深度为 \((i+j)\) 的子单元 }",
    r"\text{for every descendant $V$ at relative depth $j\ge0$}":
        r"\text{对每个后代 $V$，其相对深度为 $j\ge0$}",
    r"\text{the rule in \eqref{l:lt:score} selects }": r"\text{式~\eqref{l:lt:score} 中的规则选中 }",
    r"\text{otherwise}": r"\text{其他情形}",
    r"\text{for every }": r"\text{对每个 }",
    r"\text{ for all }": r"\text{ 对所有 }",
    r"\text{ independently}": r"\text{ 独立抽取}",
    r"\text{success}": r"\text{成功}",
    r"\text{relative to }": r"\text{相对于 }",
    r"\text{and }": r"\text{且 }",
    r"\text{net}": r"\text{网}",
    r"\text{ is reached}": r"\text{ 被访问}",
}
LEGEND = {
    "One-dimensional covering net": "一维覆盖网",
    "Scale and index: ": "尺度与索引共需 ",
    "$ bits};": "$ 比特};",
}
CELLS = {
    "Construction": "构造",
    "Estimate or information retained": "所得估计或保留的信息",
    "The cube-chart prior": "立方体坐标图先验",
    "Maximum score": "最大得分",
    "A finite maximizing-cell selection, with a one-block information bound charging half the concentration slack.":
        "从有限多个单元中选取使得分最大的单元，单块信息量上界计入集中条件松弛量的一半。",
    "Finite entropy": "有限熵",
    "Regularization of a possibly unbounded density of finite relative entropy, with finite expected termination and the complete stopping transcript retained.":
        "对相对熵有限但可能无界的密度作正则化，终止时间的期望有限，并保留完整的停止记录。",
    "Bounded-density split": "有界密度的分拆",
    "A finite partition and a depth--entropy balance; two independent block copies at the same signal control a squared state likelihood.":
        "作有限划分，平衡深度与熵。在同一信号下用两个独立的块副本控制状态似然的平方。",
    "Likelihood truncation": "似然截断",
    "A finite-horizon success bound from explicitly bounded exceptional mass and a pointwise density bound on the surviving histories.":
        "利用例外集质量的显式界和保留下来的历史上的逐点密度界，得出有限时限内的成功概率界。",
    "The uniform spherical prior": "球面均匀先验",
    "Grid refinement": "网格细分",
    "Unconditional information in the full history, including the entire selected grid-cell label after each block.":
        "全部历史中的无条件信息量，包括每块之后选中的网格单元的完整标签。",
    "Side projection": "辅助投影",
    "Information in the full state history conditional on one fixed Gaussian side observation; predicting adaptive cells bounds the conditional entropy of their labels.":
        "给定一个固定的高斯辅助观测时全部状态历史中的信息量。通过预测自适应单元，估计其标签的条件熵。",
    "Separated tuples": "分离元组",
    r"A terminating radius refinement and an equal-label tuple of controlled affine volume; a sliced-entropy recurrence for at most \(d\) blocks.":
        r"可终止的半径细化过程和仿射体积受控的等标签元组。给出适用于至多 \(d\) 个块的切片熵递推式。",
    "Predecessor spans": "前驱点的仿射包",
    "A selected posterior draw and a discrete smaller-ball code, paid by radius reduction, for possibly unbounded finite-entropy posteriors.":
        "对熵有限但密度可能无界的后验分布，选取一个后验样本，并利用半径的缩减来抵偿较小球的离散编码代价。",
}


def clean(s):
    return re.sub(r"\s+", "", s)


def translate_table(table):
    text = " ".join(table.split())
    text = re.sub(r"\(Section~(\\ref\{[^{}]+\})\)", r"（第~\1 节）", text)
    for en, zh in CELLS.items():
        text = text.replace(en, zh)
    return text


def expected(src):
    def cite(match):
        note = " ".join(match[2].split())
        if note not in LOCATORS:
            raise ValueError(f"unreviewed localization locator {note}")
        return f"{match[1]}[{LOCATORS[note]}]{{{match[3]}}}"

    s = CITE.sub(cite, src)
    for en, zh in ANNOTATIONS.items():
        s = s.replace(en, zh)
    for en, zh in LEGEND.items():
        s = s.replace(en, zh)
    return s


def compare(src, zh):
    a = [clean(translate_table(t)) for t in TABULAR.findall(src)]
    if a != [clean(t) for t in TABULAR.findall(zh)]:
        raise ValueError("localization table or section number changed")
    s = expected(src)
    if CITE.findall(s) != CITE.findall(zh):
        raise ValueError("localization citation locator or key changed")
    if list(map(clean, FIGURE.findall(s))) != list(map(clean, FIGURE.findall(zh))):
        raise ValueError("predecessor-span diagram differs")
    for text in ANNOTATIONS.values():
        if s.count(text) != zh.count(text):
            raise ValueError(f"localization annotation changed {text}")
    return s
