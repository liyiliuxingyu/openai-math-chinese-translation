"""核对第 275 篇的引文定位、公式内的文字和四幅含文字的 TikZ 图。"""
import re

CITE = re.compile(r"(\\cite[tp]?)\[([^]]+)\]\{([^{}]+)\}")
LOCATORS = {
    "Corollary~1": "推论~1",
    "Corollary~2.7": "推论~2.7",
    "Definition~2.14 and Fact~2.15": "定义~2.14 和事实~2.15",
    "Lemma~1": "引理~1",
    "Problem~16, p.~465": "问题~16，第~465 页",
    "Theorem~3.14": "定理~3.14",
    r"\S0.3, Theorem~1 in \S0.4, and \S1.1(5)": "第~0.3 节、第~0.4 节的定理~1 和第~1.1 节第~(5) 项",
    r"\S0.4": "第~0.4 节",
    r"\S1.1(1),(6)": "第~1.1 节第~(1)、(6) 项",
    r"\S3": "第~3 节",
    r"\S4, Theorems~3--4": "第~4 节，定理~3--4",
    "pp.~301--304": "第~301--304 页",
}
ANNOTATIONS = {
    r"\hbox{ sufficiently large}": r"\hbox{ 充分大}",
    r"\hbox{for every fixed }": r"\hbox{对每个固定的 }",
    r"\hbox{for all }": r"\hbox{对所有 }",
    r"\hbox{or}": r"\hbox{或}",
    r"\hbox{on sources with }": r"\hbox{若源项满足 }",
    r"\hbox{whenever }": r"\hbox{只要 }",
    r"\hbox{strict positive local $j$-increments}": r"\hbox{严格为正的局部 $j$ 增量}",
    r"\hbox{if $w_A\ne0$ is visible, or in exact mode}": r"\hbox{若 $w_A\ne0$ 可见，或在精确模式下}",
    r"\hbox{otherwise}": r"\hbox{其他情形}",
    r"\hbox{on the physical graph}": r"\hbox{在物理图像上}",
    r"\text{first free}": r"\text{首个自由尺度}",
    r"\text{last dependent}": r"\text{最后一个依赖尺度}",
    r"\text{old last dependent}": r"\text{原来的最后一个依赖尺度}",
    r"\text{ large}": r"\text{ 充分大}",
    r"\text{ fixed}": r"\text{ 固定}",
    r"\text{constant}": r"\text{常数}",
}
HEADINGS = dict(Theorem="定理", Proposition="命题", Lemma="引理", Corollary="推论",
                Definition="定义", Assumption="假设", Example="例", Remark="注")
# 图内文字逐一对应，保留原参数、坐标、连线、阴影和图中标号。图注另作逐项比较。
LEGENDS = {
    "proof-roadmap": {
        "Abstract isolated-zero criterion": "孤立零点的抽象判据",
        "Verified passage packets": "已验证的过渡展开包",
        "Finite geometric templates; reductions to transfer models": r"有限几何模板与\\到传递模型的化归",
        "Matching systems: absolute isolated-zero finiteness": "匹配系统的孤立零点绝对有限性",
        "for every finite system in the required differential and algebraic closure": "适用于所需微分与代数闭包中的每个有限系统",
        "Projection count for regular fibers": "正则纤维的投影计数",
        r"Uniform hyperbolic-cycle bound\\in a fixed square": r"固定正方形内\\双曲极限环数目的一致界",
        "A bound depending only on degree, throughout the plane": "在整个平面上得到仅依赖于次数的界",
        "terminal reductions": "终端化归",
        r"rotation and\\rescaling": "旋转与尺度变换",
        r"Sections~\ref{sec:flags}--\ref{sec:elimination}": r"第~\ref{sec:flags}--\ref{sec:elimination} 节",
        r"Sections~\ref{sec:additive}--\ref{sec:mixed}": r"第~\ref{sec:additive}--\ref{sec:mixed} 节",
        r"Sections~\ref{sec:subdivision}--\ref{sec:terminal}": r"第~\ref{sec:subdivision}--\ref{sec:terminal} 节",
        r"Theorem~\ref": r"定理~\ref",
    },
    "coupled-bands": {
        "Used band $1$": "已用带域 $1$",
        "Used band $2$": "已用带域 $2$",
        "Outer band $3$": "外带域 $3$",
        "Level-$3$ outer fringe": "第 $3$ 层外缘",
        "Real ray": "实射线",
        r"Selected $1$-good join\\collar cost $U=V_1$": r"选定的 $1$ 级良好接缝\\领形邻域代价 $U=V_1$",
        r"Selected $2$-good join\\collar cost $U=V_2$": r"选定的 $2$ 级良好接缝\\领形邻域代价 $U=V_2$",
        r"Available $3$-good contour\\not yet a join": r"可用的 $3$ 级良好围道\\尚未用作接缝",
        r"Outer side\\": r"外侧边界\\",
        "$u$ increases": "$u$ 增大",
        "Upper half of the $s$-domain; schematic, not to scale": "$s$ 域的上半部分（示意图，未按比例绘制）",
    },
    "retained-charges": {
        "fixed $a": "固定 $a",
        "fixed $b_f": "固定 $b_f",
        r"omitted\\": r"略去的区域\\",
        "schematic charge region; not to scale": "荷数区域示意图（未按比例绘制）",
    },
    "matching-arguments": {
        "Independent arguments": "独立自变量",
        "Proposed endpoints": "候选端点",
        "with argument ties": "施加自变量约束后",
        "Nearby endpoints may mismatch": "附近端点可能不匹配",
        "Matching endpoints": "匹配的端点",
        r"impose\\": r"施加\\",
    },
}
PICTURE = re.compile(r"\\begin\{tikzpicture\}.*?\\end\{tikzpicture\}", re.S)


def expected(name, src):
    def cite(match):
        note = " ".join(match[2].split())
        if note not in LOCATORS:
            raise ValueError(f"unknown limit-cycle citation locator {note}")
        return f"{match[1]}[{LOCATORS[note]}]{{{match[3]}}}"

    s = CITE.sub(cite, src)
    for en, zh in ANNOTATIONS.items():
        s = s.replace(en, zh)
    if name == "macros.tex":
        for en, zh in HEADINGS.items():
            s = s.replace("{" + en + "}", "{" + zh + "}")
    if name.startswith("figures/"):
        key = name.removeprefix("figures/").removesuffix(".tex")
        if key not in LEGENDS or len(PICTURE.findall(s)) != 1:
            raise ValueError(f"unknown limit-cycle diagram {name}")
        pic = PICTURE.search(s)
        body = pic[0]
        for en, zh in LEGENDS[key].items():
            if en not in body:
                raise ValueError(f"missing diagram label {en}")
            body = body.replace(en, zh)
        s = s[:pic.start()] + body + s[pic.end():]
    return s


# 同一段中交叉引用、公式或引文彼此交换位置，逐类计数仍可能相同。
# 本文另比对它们混排的顺序。行内及展示式内部只合并空白，不忽略正负号和分隔符。
EVENT = re.compile(
    r"\\begin\{(equation\*?|align\*?|gather\*?|multline\*?|alignat\*?)\}.*?\\end\{\1\}"
    # 第 6 节的表格中，\\[3pt] 是带间距的换行，不能把第二个斜杠当作展示式开头。
    r"|\\\\(?:\[[^]]*\])?|(?<!\\)&|\\(?:toprule|midrule|bottomrule)\b"
    r"|(?<!\\)\\\[.*?\\\]|(?<!\\)\\\(.*?\\\)|(?<!\\)\$.*?(?<!\\)\$"
    r"|\\(?:label|(?:eq|[Cc])?ref|input|begin|end)\{[^{}]+\}"
    r"|\\cite[pt]?(?:\[[^]]*\])?\{[^{}]+\}"
    r"|\\(?:item|(?:sub)*section)\b", re.S,
)


def events(s):
    return [" ".join(m[0].split()) for m in EVENT.finditer(s)]


def compare(name, src, zh):
    s = expected(name, src)
    if CITE.findall(s) != CITE.findall(zh):
        raise ValueError("limit-cycle citation locator or key differs")
    labels = re.compile(r"\\(?:text|hbox)\{[^{}]*\}")
    if labels.findall(s) != labels.findall(zh):
        raise ValueError("limit-cycle math annotation or order differs")
    if name.startswith("sections/") and s.count(r"\emph{") != zh.count(r"\emph{"):
        raise ValueError("limit-cycle emphasis count differs")
    if name.startswith("sections/") and events(s) != events(zh):
        raise ValueError("limit-cycle formula or reference sequence differs")
    if name == "macros.tex" and s.strip() != zh.strip():
        raise ValueError("limit-cycle macro or theorem heading differs")
    if PICTURE.findall(s) != PICTURE.findall(zh):
        raise ValueError("limit-cycle diagram or label differs")
    return s
