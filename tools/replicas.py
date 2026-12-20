"""第 268 篇的引文定位和公式内文字。"""
import re

LOCATORS = {
    "Appendix~A.1, Lemmas~14--15": "附录~A.1，引理~14--15",
    "Definition~2.10 and Theorem~3.1, pp.~423 and 426--427":
        "定义~2.10 和定理~3.1，第~423、426--427 页",
    "Equations (1.1)--(1.2)": "式~(1.1)--(1.2)",
    "Equations~(1.1)--(1.2)": "式~(1.1)--(1.2)",
    "Lemma 1": "引理~1",
    "Lemma~1": "引理~1",
    "Proposition 16": "命题~16",
    "Proposition~16": "命题~16",
    "Proposition~7.1 and Lemma~7.2": "命题~7.1 和引理~7.2",
    "Section 5": "第~5 节",
    "Section~2.2.1": "第~2.2.1 节",
    "Section~5": "第~5 节",
    "Section~III": "第~III 节",
    "Sections 3.3 and 6": "第~3.3、6 节",
    "Sections~3.3 and~6": "第~3.3、6 节",
    "Sections~3.3--3.4": "第~3.3--3.4 节",
    "Theorem 3.1": "定理~3.1",
    "Theorem~1": "定理~1",
    "Theorem~1 and Section~2": "定理~1 和第~2 节",
    "Theorem~1.2": "定理~1.2",
    "Theorem~2": "定理~2",
    "Theorem~3.1": "定理~3.1",
    "Theorems~3 and~10": "定理~3 和~10",
    "p.~259": "第~259 页",
}
ANNOTATIONS = {
    r"\text{angular error}": r"\text{角误差}",
    r"\text{ or }": r"\text{ 或 }",
    r"\text{conditionally on }": r"\text{条件为 }",
    r"\text{when }": r"\text{当 }",
    r"\text{where }": r"\text{其中 }",
    r"\text{relative to }": r"\text{相对于 }",
    r"\hbox{relative to }": r"\hbox{相对于 }",
}
CITE = re.compile(r"(\\cite[tp]?)\[([^]]+)\]\{([^{}]+)\}")


TABLE = re.compile(r"\\begin\{tabular\}(.*?)\\end\{tabular\}", re.S)
CELLS = {
    "Comparison": "比较方法",
    "Geometric identity": "几何恒等式",
    "Projected comparison": "投影后的比较",
    "Conditioning": "条件",
    "Gaussian selector": "高斯选择函数",
    "Spherical equal-label measure": "球面等标签测度",
    "Normalized determinant likelihood": "归一化的行列式似然",
    "Current state": "当前状态",
    "Distance bins": "距离分档",
    "Fixed mixture of height bins": "高度各档的固定混合",
    "Haar frame": "Haar 标架",
    "Successive Haar height insertion": "逐次插入 Haar 高度",
    "Distance distribution functions": "距离分布函数",
    "Synthetic Gaussian": "合成高斯投影",
    "Spherical and Gaussian equal-label measures": "球面及高斯等标签测度",
    "Projected-prior likelihood with random covariance": "具有随机协方差的投影先验似然",
    "Full history": "全部历史",
    "Stiefel incidence": "Stiefel 关联",
    "Regular-incidence coarea": "正则关联的余面积公式",
    "Conditional product law and density ratio": "条件乘积分布和密度比",
}


def tables(src, translate):
    result = []
    for table in TABLE.findall(src):
        text = " ".join(table.split())
        if translate:
            for en, zh in CELLS.items():
                text = text.replace(en, zh)
        result.append(re.sub(r"\s+", "", text))
    return result


def expected(src):
    def cite(m):
        note = " ".join(m[2].split())
        if note not in LOCATORS:
            raise ValueError(f"unreviewed replica locator {note}")
        return f"{m[1]}[{LOCATORS[note]}]{{{m[3]}}}"

    s = CITE.sub(cite, src)
    for en, zh in ANNOTATIONS.items():
        s = s.replace(en, zh)
    return s


def compare(src, zh):
    if tables(src, True) != tables(zh, False):
        raise ValueError("replica comparison table differs")
    s = expected(src)
    if CITE.findall(s) != CITE.findall(zh):
        raise ValueError("replica citation locator or key changed")
    for text in ANNOTATIONS.values():
        if s.count(text) != zh.count(text):
            raise ValueError(f"replica annotation changed {text}")
    return s
