"""核对第 272 篇引文中的定理号、公式条件和残差球面的 TikZ 源文件。"""
import re

CITE = re.compile(r"(\\cite[tp]?)\[([^]]+)\]\{([^{}]+)\}")
LOCATORS = {
    "Corollary~3.2, equation~(3.5)": "推论~3.2，式~(3.5)",
    "Section~1.1, Conjecture~1": "第~1.1 节，猜想~1",
    "Section~1.1, equation~(2)": "第~1.1 节，式~(2)",
    "Section~2": "第~2 节",
    "Section~7, Lemma~12": "第~7 节，引理~12",
    "Section~8, Theorem~4 and Corollary~1": "第~8 节，定理~4 和推论~1",
    "Theorem~1": "定理~1",
}

ANNOTATIONS = {
    r"\mathrm{success}": r"\text{成功}",
    r"\mathrm{output}": r"\text{输出}",
    r"\text{current state}": r"\text{当前状态}",
    r"\text{for every }": r"\text{对每个 }",
    r"\text{if }": r"\text{若 }",
    r"\text{ uniform of dimension }": r"\text{ 是维数为 }",
    r"\text{ in }": r"\text{ 的均匀随机子空间，位于 }",
}
# 将两个标签移到圆外，图中向量、各点、圆和引线的坐标保持不变。
LEGEND = {
    "node[midway,right=5pt]": "node[midway,right=16pt]",
    "node[below right=3pt]": "node[right=18pt]",
    r"row-space projection\\fixed by the labels": r"由标签确定的\\行空间投影",
    r"uniform residual\\direction in \(K\)": r"\(K\) 中均匀分布的\\残差方向",
}


def expected(src):
    def cite(match):
        note = " ".join(match[2].split())
        if note not in LOCATORS:
            raise ValueError(f"unknown subsphere locator {note}")
        return f"{match[1]}[{LOCATORS[note]}]{{{match[3]}}}"

    s = CITE.sub(cite, src)
    for en, zh in {**ANNOTATIONS, **LEGEND}.items():
        s = s.replace(en, zh)
    return s


def compare(src, zh):
    s = expected(src)
    if CITE.findall(s) != CITE.findall(zh):
        raise ValueError("subsphere citation locator or key differs")
    for phrase in ANNOTATIONS.values():
        if s.count(phrase) != zh.count(phrase):
            raise ValueError(f"subsphere annotation changed {phrase}")
    if r"\begin{tikzpicture}" in src and s.strip() != zh.strip():
        raise ValueError("residual sphere diagram or label differs")
    return s
