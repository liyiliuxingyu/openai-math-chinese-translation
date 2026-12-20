"""第 266 篇。逐项核对公式中的文字、带定位符的引文和两幅图的绘制指令。"""
import re

LOCATORS = {
    "Algorithm~2 and Theorem~2.3": "算法~2 和定理~2.3",
    "Algorithm~3.3 and Section~6.3": "算法~3.3 和第~6.3 节",
    "Appendix~C.2": "附录~C.2",
    "Appendix~E, Algorithm~E.1 and Theorem~E.2": "附录~E、算法~E.1 和定理~E.2",
    "Definition~1 and Lemmas~2 and~4": "定义~1 及引理~2 和~4",
    "Proposition~3.2 and Theorem~3.3": "命题~3.2 和定理~3.3",
    "Section~2.1": "第~2.1 节",
    "Section~2.1, Equation~(3), Theorem~1": "第~2.1 节、式~(3)、定理~1",
    "Section~2.3": "第~2.3 节",
    "Section~3 and Theorem~1": "第~3 节和定理~1",
    "Section~4.2": "第~4.2 节",
    "Section~5.1, Equations~(5.5)--(5.6)": "第~5.1 节、式~(5.5)--(5.6)",
    "Section~5.3.3, Lemma~39 and Theorem~45": "第~5.3.3 节、引理~39 和定理~45",
    "Theorem~1.1": "定理~1.1",
    "Theorem~1.1 and Corollary~1.4": "定理~1.1 和推论~1.4",
    "Theorem~1.3": "定理~1.3",
    "Theorem~3.2(ii)": "定理~3.2(ii)",
    "Theorem~5.6": "定理~5.6",
    "Theorem~7.1(i)": "定理~7.1(i)",
    "arXiv version~2, Definition~2.1 and Theorem~2.4": "arXiv 第~2 版、定义~2.1 和定理~2.4",
}
ANNOTATIONS = {
    r"\text{for every }": r"\text{对每个 }",
    r"\text{almost surely}": r"\text{几乎必然}",
    r"\text{ independent}": r"\text{ 相互独立}",
    r"\hbox{and}": r"\hbox{和}",
    r"\text{one-slot split}": r"\text{单槽二分}",
    r"\text{child's role}": r"\text{子例程的作用}",
    r"\text{child labels}": r"\text{子例程的标号}",
    r"\text{term of }E_f\text{ in an }\mathsf M\text{ parent}":
        r"\mathsf M\text{ 型父例程中 }E_f\text{ 的项}",
    r"\text{term of }E_f\text{ in an }\mathsf S\text{ parent}":
        r"\mathsf S\text{ 型父例程中 }E_f\text{ 的项}",
    r"\text{any other term, or the }\mathsf M\text{ position anchor}":
        r"\text{其他任一项或 }\mathsf M\text{ 的位置锚点}",
    r"\text{and use seeds }": r"\text{并使用种子 }",
}
FIGURES = {
    "the sole closing trace: cost": "唯一一次闭合取迹，代价为",
    "order $P_1": "顺序为 $P_1",
    "{input}": "{输入}",
    "{output}": "{输出}",
    "parent routine": "父例程",
    r"mean routine\\at $x_1$": r"均值例程\\在 $x_1$ 处",
    r"mean routine\\at supplied $x_2$": r"均值例程\\在给定的 $x_2$ 处",
    "supplies center": "提供中心",
    "solid: routine parentage": "实线表示例程的父子关系",
    "dashed: expression dependence": "虚线表示表达式的依赖关系",
}
CITE = re.compile(r"(\\cite[tp]?)\[([^]]+)\]\{([^{}]+)\}")
DRAWING = re.compile(r"\\begin\{tikzpicture\}.*?\\end\{tikzpicture\}", re.S)


def expected(src):
    def cite(m):
        note = " ".join(m[2].split())
        if note not in LOCATORS:
            raise ValueError(f"unreviewed sampling locator {note}")
        return f"{m[1]}[{LOCATORS[note]}]{{{m[3]}}}"

    s = CITE.sub(cite, src)
    for a, b in ANNOTATIONS.items():
        s = s.replace(a, b)
    return s


def compare(src, zh):
    s = expected(src)
    if CITE.findall(s) != CITE.findall(zh):
        raise ValueError("sampling citation locator or key changed")
    for text in ANNOTATIONS.values():
        if s.count(text) != zh.count(text):
            raise ValueError(f"sampling annotation changed {text}")
    if DRAWING.search(s) or DRAWING.search(zh):
        for a, b in FIGURES.items():
            s = s.replace(a, b)
        if DRAWING.findall(s) != DRAWING.findall(zh):
            raise ValueError("sampling drawing or label differs")
    return s
