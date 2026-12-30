"""Structural checks for the 25 December edition of paper 0758."""
import re

from artin_interpolation import WRAPPER
from bsd_equivariant import check_index, figure_tokens, statement_aliases

SOURCE = "\\newcommand{\\inArtin}[2]{\\href{../Artin-holomorphy-and-positive-interpolation-December-25-2026/paper.pdf\\##1.#2}{#2}}"
PINNED = "\\newcommand{\\inArtin}[2]{\\href{https://raw.githubusercontent.com/openai/math/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Artin-holomorphy-and-positive-interpolation-December-25-2026/paper.pdf\\#nameddest=#1.#2}{#2}}"
RESERVE = "\\newcommand{\\reservehead}[1]{\n  \\AtBeginEnvironment{#1}{\\crefalias{theorem}{#1}}\n  \\BeforeBeginEnvironment{#1}{\\Needspace{3.5\\baselineskip}}}"
INDEX_EN = r"""[1]{\hyperref[#1]{\pageref*{#1}}}
\newcommand{\ixpair}[2]{\ixpage{#1}
  \ifnum\getpagerefnumber{#1}=\getpagerefnumber{#2}\relax
  \else, \ixpage{#2}\fi}
\newcommand{\ixhead}[1]{\par\smallskip{\bfseries\color{linkink}#1}\par\nobreak}
\newcommand{\ixterm}[2]{\noindent#1\nobreak\enspace\dotfill\enspace\mbox{#2}\par}
\newcommand{\ixsubterm}[2]{\nobreak\ixterm{\quad #1}{#2}}
\setlength{\parindent}{0pt}
\setlength{\multicolsep}{0pt}
\setlength{\columnsep}{.055\textwidth}
\begin{multicols}{2}\raggedcolumns\small
\setlength{\baselineskip}{11.10pt}
"""
INDEX_ZH = r"""[1]{\hyperref[#1]{\pageref*{#1}}}
\newcommand{\ixpair}[2]{\ixpage{#1}
  \ifnum\getpagerefnumber{#1}=\getpagerefnumber{#2}\relax
  \else, \ixpage{#2}\fi}
\newcommand{\ixinitial}{}
\newcommand{\ixhead}[1]{\par\penalty-60\smallskip
  \def\ixinitial{\makebox[0pt][r]{{\bfseries\color{linkink}#1}\hspace{.6em}}\let\ixinitial\empty}}
\newcommand{\ixparent}[1]{\leavevmode\ixinitial#1\par\nobreak}
\newcommand{\ixterm}[2]{\hangindent=1.5em\noindent\ixinitial#1\nobreak\enspace\dotfill\enspace\mbox{#2}\par}
\newcommand{\ixsubterm}[2]{\nobreak\ixterm{\hspace*{1em}#1}{#2}}
\setlength{\parindent}{0pt}
\setlength{\multicolsep}{0pt}
\setlength{\parskip}{0pt plus 1pt minus .45pt}
\setlength{\smallskipamount}{1.8pt}
\setlength{\columnsep}{3.2em}
\interlinepenalty=10000
\begin{multicols}
{2}\raggedcolumns\small
\setlength{\baselineskip}{10.8pt}
"""

PREDICATES = {
    "{Synthetic arithmetic complexes}": "{综合算术复形}",
    "{Algebraic side}": "{代数一侧}",
    "{Analytic side}": "{解析一侧}",
    "Galois cohomology and Selmer complexes": "Galois 上同调和 Selmer 复形",
    "Periods and canonical heights": "周期和典范高度",
    "Logarithmic determinants": "对数行列式",
    "$\\log|L(E,s)|$ via the Euler product": "由 Euler 乘积求 $\\log|L(E,s)|$",
    "\\text{ factors}": "\\text{ 个因子}",
    ",text width=8cm,inner sep=4pt": ",minimum width=8cm,inner sep=4pt",
    ",text width=4.15cm,inner sep=4pt": ",minimum width=4.15cm,inner sep=4pt",
    "Bundle degrees from the explicit formula\\\\and intersections at the places": "利用显式公式及各素位处的相交\\\\计算丛的次数",
    "First sharp tensor system with jet laws": "第一个满足喷射律的锐张量系统",
    "Equations on copies of these sections\\\\Entropy inequality (": "这些截面各副本上的方程\\\\熵不等式（",
    "\\Cref{cr:grid})};": "\\Cref{cr:grid}）};",
    "Sharp tensor system with the entropy inequality": "满足熵不等式的锐张量系统",
    "Synthetic Riemann--Roch\\\\on the first system": "第一个系统上的综合\\\\Riemann--Roch 公式",
    "Both main theorems\\\\on the same system": "同一系统上的\\\\两个主要定理",
    "side/.style={font=\\small\\scshape}": "side/.style={font=\\small\\bfseries}",
    "\\quad\\text{on }G\\setminus\\{1_G\\}.": "\\quad\\text{在 }G\\setminus\\{1_G\\}\\text{ 上}.",
    "\\mathrm{active\\ in\\ the\\ orbit}": "\\text{为该轨道中的活跃点}",
    "\\text{active red }x": "\\text{活跃红点 }x",
    "\\text{active blue }y": "\\text{活跃蓝点 }y",
    "{\\rm on\\ that\\ side}": "\\text{在该方}",
    "{\\rm opposite}": "\\text{在对方}",
    "{selected};": "{选中};",
    "{charge per unit weight};": "{单位权的分摊额};",
    "\\text{mass of the profile\n                          in $i$-units for $i,j$}": "\\text{按 $i$ 的单位计算的 $i,j$ 轮廓函数的质量}",
    "p\\text{ null}": "p\\text{ 为零能接缝}",
    "v\\ {\\rm child\\ of}\\ i": "v\\text{ 为 }i\\text{ 的子顶点}",
    "\\text{ a nonroot}": "\\text{ 不是根}",
    "\\qquad\\text{in }W(D)": "\\qquad\\text{在 }W(D)\\text{ 中}",
    "{vertical depth};": "{竖直深度};",
    "{horizontal depth $t$};": "{水平深度 $t$};",
    "\\quad\\text{into}\\quad": "\\quad\\text{嵌入到}\\quad",
    "V\\ {\\rm null}": "V\\text{ 零能}",
    "M\\text{ matching in }\\Gamma": "M\\text{ 为 }\\Gamma\\text{ 的匹配}",
    "\\text{evaluation}": "\\text{求值}",
    "\\text{as }b/R(z)\\to0": "\\text{当 }b/R(z)\\to0\\text{ 时}",
    "\\text{whenever } b(x)c(y)>0.": "\\text{只要 } b(x)c(y)>0\\text{ 即成立。}",
    "\\text{cells}": "\\text{各单元}",
    "\\text{band length}": "\\text{频带长度}",
    "{\\rm rational}": "\\text{有理}",
    "\\text{tuple}": "\\text{元组}",
    "\\text{ at }v,": "\\quad\\text{在 }v\\text{ 处},",
    "\\hbox{or}": "\\hbox{或}",
    "\\text{label}": "\\text{标号}",
    "\\text{collision}": "\\text{碰撞}",
    "\\text{age}": "\\text{龄}",
    "{\\rm boxes}": "{\\text{盒子}}",
    "\\text{has kernel}": "\\text{的核为}",
    "\\text{if } f(x)g(y)>0.": "\\text{只要 } f(x)g(y)>0\\text{ 即成立。}",
    "\\text{probe}": "\\text{探针}",
    "\\text{after crossing}": "\\text{交越后}",
    "\\text{in original coordinates}": "\\text{在原坐标中}",
    "{bound loss on the full triangle}": "{估计整个三角形上的损失}",
    "{count the rectangle killed}": "{计算被消去的矩形的秩}",
    "\\mathrm{mesh}": "\\text{网格步长}",
    "{Pairs with $m_1+m_2=0$}": "{满足 $m_1+m_2=0$ 的数对}",
    "{Pairs with $|m_1+m_2|\\le 3$}": "{满足 $|m_1+m_2|\\le 3$ 的数对}",
    "\\text{weakly}": "\\text{（弱收敛）}",
    "\\text{ as specified}": "\\text{ 为指定的素位}",
    "\\text{for all }y,": "\\text{对所有 }y,",
    "\\text{where }r_{x,*}(y)>0 .": "\\text{当 }r_{x,*}(y)>0\\text{ 时}.",
    "\\operatorname{mesh}": "\\text{网格步长}",
    "\\text{tape}": "\\text{数据带}",
    "\\text{prior}": "\\text{预设条件}",
    "\\text{increments}": "\\text{增量}",
    "\\text{width}": "\\text{宽度}",
    "\\text{modification on first grade}": "\\text{第一分次商上的修改}",
    "\\text{ saturated}": "\\text{ 饱和}",
    "{depth};": "{深度};",
    "\\quad\\text{on }E_w,": "\\quad\\text{在 }E_w\\text{ 上},",
    "\\text{on the residual event}": "\\text{在剩余事件上}",
    "\\text{almost surely}": "\\text{几乎必然}",
    "\\text{two colors}": "\\text{两种颜色}",
    "\\text{for all }i": "\\text{对一切 }i",
    "\\text{ maps to } f\\text{ by two integral local maps}": "\\text{ 映到 } f\\text{（经两个整局部映射）}",
    "a\\text{ old}": "a\\text{ 为旧张量}",
    "\\text{if } bA=Cb_1": "\\text{若 } bA=Cb_1",
    "0/Paired evaluations,5.5/Moving an anchor": "0/成对求值,5.5/移动锚点",
    "\\node[below] at (R) {root};": "\\node[below] at (R) {根};",
    "\\text{root}": "\\text{根}",
    "\\text{nonexceptional finite places}": "\\text{非例外有限素位}",
    "{Parent};": "{父立方体};",
    "{discard};": "{舍去};",
    "{Output bound};": "{输出界};",
    "{Translate by \\(s\\)};": "{平移 \\(s\\)};",
    "\\text{for each }j": "\\text{对每个 }j",
    "\\#\\text{terms}": "\\#\\text{项}",
    "U\\text{ in }S": "U\\text{ 属于 }S",
    "\\text{total paid cost}": "\\text{付费操作的总代价}",
    "\\text{chosen error}": "\\text{选定的误差}",
    "\\text{initial cells }C": "\\text{初始胞腔 }C",
    "\\quad\\text{on }t_i,": "\\quad\\text{在 }t_i\\text{ 上},",
    "{scale for discarding errors in the quotient}": "{在商中舍去误差的尺度}",
    "\\text{cutoff in } r \\text{ and order to impose}": "r\\text{ 的截断值及要施加的阶}",
    "{radius retained for basic generators}": "{为基本生成元保留的半径}",
    "{thickness of the shell}": "{壳层厚度}",
    "{radius retained for linear auxiliaries}": "{为线性辅助元保留的半径}",
    "{Linear factor};": "{线性因子};",
    "{Product};": "{乘积};",
    "{imposed order $\\ge R$};": "{要求阶 $\\ge R$};",
    "\\text{total cost}": "\\text{总代价}",
    "\\text{for all }j": "\\text{对所有 }j",
    "\\text{the $B'$ component maps to zero under truncation to }": "\\text{$B'$ 分量在截断到下列深度时映为零}\\quad ",
    "\\text{for all such }J,b": "\\text{对所有这样的 }J,b",
    "\\text{ for all }i\\in A": "\\text{ 对所有 }i\\in A",
    "\\text{copy steps}": "\\text{复制步骤}",
    "\\text{converges}": "\\text{收敛}",
    "\\xrightarrow{\\text{refine}}": "\\xrightarrow{\\text{加细}}",
    "{input of $f$};": "{$f$ 的输入};",
    "{output of $f$};": "{$f$ 的输出};",
    "{input of $g$};": "{$g$ 的输入};",
    "{output of $g$};": "{$g$ 的输出};",
    "\\text{exceptional source}": "\\text{源端例外块}",
    "\\text{exceptional target}": "\\text{目标端例外块}",
    "\\text{type}": "\\text{类型}",
    "\\text{ finite abelian}": "\\text{ 为有限阿贝尔群}",
    "\\text{new slack}": "\\text{新的松弛量}",
    "\\text{ free}": "\\text{ 自由}",
    "\\text{if }v(S)": "\\text{若 }v(S)",
    "\\text{cell }": "\\text{单元 }",
    "\\text{input class}": "\\text{输入类}",
    "\\text{multiplier}": "\\text{乘子}",
    "\\text{available at mass}": "\\text{可获取时的下调质量}",
    "\\text{mass defining the summand}": "\\text{定义直和项的下调质量}",
    "\\text{projection after multiplication}": "\\text{相乘后的投影}",
    "\\text{system}": "\\text{系统}",
    "\\text{algebra at }S": "S\\text{ 处的代数}",
    "\\text{quiet algebra}": "\\text{静默代数}",
    "\\text{volume at }S": "S\\text{ 处的体积}",
    "contact\\par": "\\ixparent{接触}",
    "cut\\par": "\\ixparent{截切}",
    "entropy\\par": "\\ixparent{熵}",
    "forest\\par": "\\ixparent{森林}",
    "packet\\par": "\\ixparent{包}",
    "perfect matchings\\par": "\\ixparent{完美匹配}",
    "protocol\\par": "\\ixparent{协议}",
    "slot\\par": "\\ixparent{槽}",
    "synthetic Riemann--Roch\\par": "\\ixparent{综合 Riemann--Roch 定理}",
    "torsion\\par": "\\ixparent{挠}",
    "\\pdfbookmark[0]{Contents}{contentsmark}": "\\pdfbookmark[1]{目录}{contentsmark}",
}

LOCATORS = {
    "Theorem~1.1": "定理~1.1",
    "p.~37": "第~37~页",
    "\\S1.2, p.~4": "\\S1.2，第~4~页",
    "Example~1.6": "例~1.6",
    "Chap.~V, Part~C, \\S1, Theorem~1": "第~V~章 C 部分，\\S1，定理~1",
    "pp.~3--5": "第~3--5~页",
    "Theorem~1.2 and Proposition~2.2": "定理~1.2 和命题~2.2",
    "p.~4": "第~4~页",
    "Theorem~\\inArtin{thm}{1.1}": "定理~\\inArtin{thm}{1.1}",
    "\\S7.1": "\\S7.1",
    "v1, \\S3.1": "v1，\\S3.1",
    "Proposition~1": "命题~1",
    "Theorem~5.17": "定理~5.17",
    "Sections~2 and~6": "第~2~节和第~6~节",
    "Corollary~6.5": "推论~6.5",
    "Example~6.14 and Corollary~6.5": "例~6.14 和推论~6.5",
    "Corollary~12.3": "推论~12.3",
    "Section~2": "第~2~节",
    "Lemma~2.6 and Proposition~2.18": "引理~2.6 和命题~2.18",
    "Lemma~2.6": "引理~2.6",
    "Example~3.8": "例~3.8",
    "Definition~5.41 and Theorem~5.62": "定义~5.41 和定理~5.62",
    "Definition~5.41 and the argument following it": "定义~5.41 及其后的论证",
    "Lemma~5.5": "引理~5.5",
    "Lemma~12.10.6": "引理~12.10.6",
    "\\S2": "\\S2",
    "proof of Lemma~2.1": "引理~2.1 的证明",
    "v2, \\S2.2": "v2，\\S2.2",
    "Proposition~2.4": "命题~2.4",
    "Theorem~2": "定理~2",
    "Lemmas~3--4 and proof of Theorem~3": "引理~3--4 和定理~3 的证明",
    "Ch.~IV, \\S3 and Ch.~VI, \\S2, Proposition~2, Corollary~$1\\sp\\prime$": "第~IV~章 \\S3 和第~VI~章 \\S2，命题~2，推论~$1\\sp\\prime$",
    "Chapter~IV, \\S3": "第~IV~章，\\S3",
    "proof of Corollary~6.13": "推论~6.13 的证明",
    "\\S4, p.~181": "\\S4，第~181~页",
    "\\S4, p.~9": "\\S4，第~9~页",
    "\\S6.2, (6.3), pp.~73--74": "\\S6.2，(6.3)，第~73--74~页",
    "Chapter~IV, Proposition~14": "第~IV~章，命题~14",
    "\\S\\S3--4": "\\S\\S3--4",
    "Definitions~2.57 and~2.59": "定义~2.57 和~2.59",
    "Definitions~8.15--8.16 and the adjoining discussion": "定义~8.15--8.16 及其相邻的讨论",
    "\\S2.1": "\\S2.1",
    "\\S8.3, pp.~831--832": "\\S8.3，第~831--832~页",
    "Lemma~3": "引理~3",
    "proof of Theorem~2.1": "定理~2.1 的证明",
    "pp.~353--354": "第~353--354~页",
    "Chapter~XII, \\S5": "第~XII~章，\\S5",
    "Lemma, (5) and the remark before (6)": "引理、(5) 和 (6) 之前的注",
    "Example~6.14": "例~6.14",
    "Section~10": "第~10~节",
    "Theorem~1, pp.~204--205, 208--209": "定理~1，第~204--205、208--209~页",
    "\\S II.1, Satz~1, (1), pp.~120--121": "\\S II.1，定理~1，(1)，第~120--121~页",
    "Theorem~1": "定理~1",
    "Sections~4--5": "第~4--5~节",
    "Definition~4.32": "定义~4.32",
    "p.~92": "第~92~页",
    "Propositions~6.104 and~6.111": "命题~6.104 和~6.111",
    "Definition~6.25(3) and Proposition~6.111": "定义~6.25(3) 和命题~6.111",
    "\\S5.1": "\\S5.1",
    "Section~6.18": "第~6.18~节",
    "Section~4.4 and Proposition~6.104": "第~4.4~节 和命题~6.104",
    "Equation~(6.66)": "式~(6.66)",
    "Proposition~6.111": "命题~6.111",
    "Lemma~6.112": "引理~6.112",
    "Theorem~2.6": "定理~2.6",
    "\\S3.9": "\\S3.9",
    "\\S4, Remark~4.3": "\\S4，注~4.3",
    "Theorem~4.41": "定理~4.41",
    "Propositions~4.21 and~4.26": "命题~4.21 和~4.26",
    "\\S4.21": "\\S4.21",
    "(4.87)": "(4.87)",
    "(4.91)": "(4.91)",
    "\\S4.22": "\\S4.22",
    "(4.101)": "(4.101)",
    "\\S4.26": "\\S4.26",
    "Sections~5.1--5.9, especially Theorem~5.29": "第~5.1--5.9~节，特别是定理~5.29",
    "Definitions~5.2--5.3 and~6.2--6.3": "定义~5.2--5.3 和~6.2--6.3",
    "Definitions~5.17--5.18 and Example~6.23": "定义~5.17--5.18 和例~6.23",
    "Definition~10.1": "定义~10.1",
    "Definition~5.17": "定义~5.17",
    "Theorem~6.66": "定理~6.66",
    "Section~5.7": "第~5.7~节",
    "Definition~10.2": "定义~10.2",
    "Definition~5.5": "定义~5.5",
    "Definitions~5.28 and~6.13": "定义~5.28 和~6.13",
    "Definition~5.57": "定义~5.57",
    "Definition~5.16": "定义~5.16",
    "Proposition~5.27": "命题~5.27",
    "Theorems~5.62, 6.58 and~6.66": "定理~5.62，6.58 和~6.66",
    "(5.23)": "(5.23)",
    "Theorem~6.58": "定理~6.58",
    "Lemma~6.69": "引理~6.69",
    "Definition~10.10": "定义~10.10",
    "proof of Proposition~6.111, p.~652": "命题~6.111 的证明，第~652~页",
    "Definitions~10.5--10.8": "定义~10.5--10.8",
    "Section~6.1 and Lemma~6.55": "第~6.1~节 和引理~6.55",
    "Definition~6.25": "定义~6.25",
    "(6.1)--(6.2)": "(6.1)--(6.2)",
    "(6.3)": "(6.3)",
    "Definitions~10.11--10.12": "定义~10.11--10.12",
    "Lemma~5.9, (5.4)": "引理~5.9，(5.4)",
    "Definition~10.13": "定义~10.13",
    "Definition~10.15": "定义~10.15",
    "Theorem~10.19": "定理~10.19",
    "Theorem~10.19\\textup{(i)--(iv)}": "定理~10.19\\textup{(i)--(iv)}",
    "Proposition~9.46": "命题~9.46",
    "Chapter~10": "第~10~章",
    "Lemma~6.55": "引理~6.55",
    "Section~9.8": "第~9.8~节",
    "proofs of Lemma~6.55 and Proposition~6.111, pp.~569, 652": "引理~6.55 和命题~6.111 的证明，第~569、652~页",
    "Lemma~5.24": "引理~5.24",
    "Definition~9.33": "定义~9.33",
    "Lemma~6.55(1)": "引理~6.55(1)",
    "(9.33)": "(9.33)",
    "Section~10.2": "第~10.2~节",
    "(9.34)": "(9.34)",
    "(10.7)": "(10.7)",
    "Lemma~9.42 and Proposition~9.43": "引理~9.42 和命题~9.43",
    "Lemma~6.55(2)": "引理~6.55(2)",
    "(9.43)": "(9.43)",
    "(9.41)": "(9.41)",
    "(9.42)": "(9.42)",
    "(10.21)": "(10.21)",
    "Lemma~10.23": "引理~10.23",
    "(10.25)": "(10.25)",
    "(10.25)--(10.27)": "(10.25)--(10.27)",
    "(10.27)": "(10.27)",
    "\\S10.4": "\\S10.4",
    "\\S10.7": "\\S10.7",
    "(10.30)": "(10.30)",
    "Definition~10.24 and \\S10.7": "定义~10.24 和\\S10.7",
    "(10.28)": "(10.28)",
    "(10.35)": "(10.35)",
    "(10.36)": "(10.36)",
    "(10.32)": "(10.32)",
    "\\S10.7, proof of (10.38)": "\\S10.7，(10.38) 的证明",
    "(10.38)": "(10.38)",
    "(10.36)--(10.38)": "(10.36)--(10.38)",
    "(10.39)": "(10.39)",
    "\\S10.8": "\\S10.8",
    "\\S10.9": "\\S10.9",
    "(10.11)": "(10.11)",
    "(10.33)": "(10.33)",
    "(10.41)": "(10.41)",
    "\\S\\S10.10--10.11": "\\S\\S10.10--10.11",
    "Definition~10.16": "定义~10.16",
    "(10.17)": "(10.17)",
    "(10.18)": "(10.18)",
    "\\S10.11": "\\S10.11",
    "Corollary~10.20": "推论~10.20",
    "Theorem~8.21": "定理~8.21",
    "Theorem~8.30(1)": "定理~8.30(1)",
    "Theorem~8.30(2)": "定理~8.30(2)",
    "\\S6.29": "\\S6.29",
    "Proposition~6.128": "命题~6.128",
    "Definition~4.33": "定义~4.33",
    "Section~6.29": "第~6.29~节",
    "Theorem~4.41(2)": "定理~4.41(2)",
    "\\S6.19": "\\S6.19",
    "(6.98)": "(6.98)",
    "Definition~6.134": "定义~6.134",
    "\\S6.33": "\\S6.33",
    "Section~6.12 and (6.46)": "第~6.12~节 和(6.46)",
    "Sections~4.2 and~6.29": "第~4.2~节和第~6.29~节",
    "(6.103)--(6.105)": "(6.103)--(6.105)",
    "Equation~(6.101)": "式~(6.101)",
    "Proposition~6.128(1)": "命题~6.128(1)",
    "Lemma~6.135": "引理~6.135",
    "Section~6.40": "第~6.40~节",
    "Lemma~6.85(2)": "引理~6.85(2)",
    "Lemma~6.101": "引理~6.101",
    "proof of Lemma~6.62": "引理~6.62 的证明",
    "\\S6.31, proof of (6.115), pp.~686--687": "\\S6.31，(6.115) 的证明，第~686--687~页",
    "Lemmas~6.116 and~6.118": "引理~6.116 和~6.118",
    "Definition~6.115": "定义~6.115",
    "(6.66)": "(6.66)",
    "(6.65), (6.74), (6.77) and Lemma~6.116": "(6.65)，(6.74)，(6.77) 和引理~6.116",
    "(6.70)--(6.72)": "(6.70)--(6.72)",
    "Section~6.19": "第~6.19~节",
    "Lemma~6.118": "引理~6.118",
    "(6.96)": "(6.96)",
    "Section~6.9": "第~6.9~节",
    "Ch.~III, \\S6, after Proposition~13": "第~III~章 \\S6，命题~13 之后",
    "Equation~(6.103)": "式~(6.103)",
    "Section~6.30": "第~6.30~节",
    "Definition~6.131": "定义~6.131",
    "Section~6.31": "第~6.31~节",
    "Theorem~4.41 and Proposition~6.111": "定理~4.41 和命题~6.111",
    "Lemma~6.132": "引理~6.132",
    "Section~6.36": "第~6.36~节",
    "Section~6.35": "第~6.35~节",
    "Sections~6.37--6.38": "第~6.37--6.38~节",
    "\\S6.35": "\\S6.35",
    "pp.~703, 706--707": "第~703、706--707~页",
    "(6) and Algorithm~1": "(6) 和算法~1",
    "Section~6.39": "第~6.39~节",
    "(6.117)--(6.122)": "(6.117)--(6.122)",
    "Section~6.33": "第~6.33~节",
    "Section~6.34": "第~6.34~节",
    "Section~6.13": "第~6.13~节",
    "p.~334, Proposition~2.95 and (4.23)": "第~334~页，命题~2.95 和(4.23)",
    "Proposition~6.87": "命题~6.87",
    "Theorem~4.41(3)": "定理~4.41(3)",
    "Definition~4.30 and Proposition~6.111": "定义~4.30 和命题~6.111",
    "Lemma~2.1": "引理~2.1",
    "Lemma~1.2.2, (1.2.2.3)": "引理~1.2.2，(1.2.2.3)",
    "\\S2.3": "\\S2.3",
    "Example~2.51": "例~2.51",
    "Example~7.23": "例~7.23",
    "Lemma~6.85(1) and \\S6.34": "引理~6.85(1) 和\\S6.34",
    "Sections~4.4 and 6.18": "第~4.4~节和第~6.18~节",
    "(6.65)": "(6.65)",
    "Proposition~6.111 and Sections~6.18--6.19": "命题~6.111 和第~6.18--6.19~节",
    "Equations~(4.31) and~(6.68)": "式~(4.31) 和~(6.68)",
    "Theorem~4.41(1)": "定理~4.41(1)",
    "Lemma~6.118 and (6.80)": "引理~6.118 和(6.80)",
    "Section~6.18, (6.68)": "第~6.18~节，(6.68)",
    "(6.47)": "(6.47)",
    "(4.9)": "(4.9)",
    "(6.50) and the ensuing trace comparison": "(6.50) 及随后的迹的比较",
    "Section~6.23": "第~6.23~节",
    "proof of Lemma~6.96": "引理~6.96 的证明",
    "Proposition~4.26 and proof of Lemma~6.101": "命题~4.26 和引理~6.101 的证明",
    "Lemma~6.85 and the proof of Lemma~6.101": "引理~6.85 和引理~6.101 的证明",
    "Theorem~5.29(2) and proof of Lemma~6.101, p.~639": "定理~5.29(2) 和引理~6.101 的证明，第~639~页",
    "proof of Lemma~6.101": "引理~6.101 的证明",
    "Theorems~5.29 and 5.62, Lemma~6.101": "定理~5.29 和~5.62，引理~6.101",
    "Proposition~4.21 and Lemma~6.101": "命题~4.21 和引理~6.101",
    "Proposition~6.100": "命题~6.100",
    "proof of Proposition~6.100": "命题~6.100 的证明",
    "Lemma~6.85": "引理~6.85",
    "\\S6.16, p.~634": "\\S6.16，第~634~页",
    "Lemma~5.24, Proposition~5.53 and Corollary~5.55": "引理~5.24，命题~5.53 和推论~5.55",
    "Proposition~5.50": "命题~5.50",
    "Proposition~5.53 and Corollary~5.55": "命题~5.53 和推论~5.55",
    "Proposition~5.53": "命题~5.53",
    "Lemma~5.9": "引理~5.9",
    "Definition~5.26, pp.~497--498": "定义~5.26，第~497--498~页",
    "Section~5.3 and Proposition~5.53": "第~5.3~节 和命题~5.53",
    "Section~5.2": "第~5.2~节",
    "Theorem~10.19, (10.13)--(10.19)": "定理~10.19，(10.13)--(10.19)",
    "Section~10.10": "第~10.10~节",
    "(10.15)": "(10.15)",
    "Definitions~11.3, 11.6 and the argument on p.~969": "定义~11.3、11.6 和第~969~页的论证",
    "Definitions~9.32--9.34": "定义~9.32--9.34",
    "proof of Lemma~6.55, (6.10)": "引理~6.55 的证明，(6.10)",
    "Lemma~5.24, Equation~(5.7)": "引理~5.24，式~(5.7)",
    "Section~5.9, Theorem~5.62": "第~5.9~节，定理~5.62",
    "Theorem~5.62": "定理~5.62",
    "Equation~(10.6)": "式~(10.6)",
    "Proposition~9.46, Equations~(9.41)--(9.42), and Lemma~11.9, (11.4)": "命题~9.46，式~(9.41)--(9.42) 及引理~11.9，(11.4)",
    "proof of Theorem~11.4, p.~980": "定理~11.4 的证明，第~980~页",
    "Lemma~5.24, Equation~(5.8)": "引理~5.24，式~(5.8)",
    "Equation~(6.4) and Lemma~6.55": "式~(6.4) 和引理~6.55",
    "Definition~6.25, rule~8": "定义~6.25，规则~8",
    "Equation~(9.43)": "式~(9.43)",
    "Lemma~6.69, (6.26), and proof of Proposition~6.121, (6.85)": "引理~6.69，(6.26) 及命题~6.121 的证明，(6.85)",
    "Definition~6.25, rule~4": "定义~6.25，规则~4",
    "Equation~(5.1)": "式~(5.1)",
    "\\S11.4, Definition~11.23 and (11.6)--(11.8)": "\\S11.4，定义~11.23 和(11.6)--(11.8)",
    "\\S11.4, (11.6)--(11.8)": "\\S11.4，(11.6)--(11.8)",
    "Lemma~11.22": "引理~11.22",
    "(5.22)": "(5.22)",
    "Equation~(10.16)": "式~(10.16)",
    "Definition~6.25, rule~5, and Lemma~5.24": "定义~6.25，规则~5 及引理~5.24",
    "Definition~5.25, (5.9)--(5.10)": "定义~5.25，(5.9)--(5.10)",
    "Lemma~5.4 and Definition~5.5": "引理~5.4 和定义~5.5",
    "Definition~5.13": "定义~5.13",
    "Definitions~5.17--5.18": "定义~5.17--5.18",
    "Definition~5.2 and Lemma~5.4": "定义~5.2 和引理~5.4",
    "Definition~5.51 and Proposition~5.53": "定义~5.51 和命题~5.53",
    "p.~122, item~3": "第~122~页，第~3~项",
    "(7.2), (7.4)--(7.5)": "(7.2)，(7.4)--(7.5)",
    "Ch.~V, \\S4, Lemma~2, p.~71": "第~V~章 \\S4，引理~2，第~71~页",
    "p.~45, lemma and Satz~3": "第~45~页，引理和定理~3",
    "Chapter~VI, Theorem~7.2 and Metatheorem~7.3": "第~VI~章，定理~7.2 和元定理~7.3",
    "Theorem~5.29 and Section~5.6": "定理~5.29 和第~5.6~节",
    "Section~5.9 and Theorem~5.62": "第~5.9~节 和定理~5.62",
    "p.~519 and Theorems~9--10, pp.~525--526": "第~519~页 和定理~9--10，第~525--526~页",
    "p.~28": "第~28~页",
    "Definitions~3.1--3.4 and Theorem~3.5": "定义~3.1--3.4 和定理~3.5",
    "Definition~4.66 and Lemma~4.67": "定义~4.66 和引理~4.67",
    "Example~10 and (3), pp.~5--6": "例~10 和(3)，第~5--6~页",
    "slides~14--15": "第~14--15~张幻灯片",
    "Theorems~1.1 and~5.3": "定理~1.1 和~5.3",
    "\\S6, Theorem~6": "\\S6，定理~6",
    "pp.~127--128": "第~127--128~页",
    "Theorem~4, p.~7": "定理~4，第~7~页",
    "\\S1.3.2, Propositions~1 and~2": "\\S1.3.2，命题~1 和~2",
    "second argument in the proof of Lemma~1.5.16 and Exercise~1.5.17": "引理~1.5.16 证明中的第二种论证及习题~1.5.17",
    "Example~4.49": "例~4.49",
    "Proposition~4.54 and Sections~4.12--4.16": "命题~4.54 和第~4.12--4.16~节",
    "Section~4.12": "第~4.12~节",
    "Definition~4.51": "定义~4.51",
    "Definition~4.52": "定义~4.52",
    "Definitions~4.55 and~4.58": "定义~4.55 和~4.58",
    "Definition~B.3 and Proposition~B.4": "定义~B.3 和命题~B.4",
    "Proposition~9.2": "命题~9.2",
    "Definitions~4.59--4.60": "定义~4.59--4.60",
    "\\S4.14, (4.60)": "\\S4.14，(4.60)",
    "Definition~4.61": "定义~4.61",
    "\\S4.15": "\\S4.15",
    "Definition~4.62": "定义~4.62",
    "\\S4.13, after Definition~4.55 through (4.51)": "\\S4.13，定义~4.55 之后至式~(4.51)",
    "Equation~(4.51)": "式~(4.51)",
    "Equation~(4.67)": "式~(4.67)",
    "(4.72)--(4.73)": "(4.72)--(4.73)",
    "Definitions~4.7 and~4.8(1)": "定义~4.7 和~4.8(1)",
    "Section~5.6": "第~5.6~节",
    "Proposition~4.54": "命题~4.54",
    "Section~4.50": "第~4.50~节",
    "Section~4.34": "第~4.34~节",
    "Lemma~4.67": "引理~4.67",
    "Sections~4.50--4.56": "第~4.50--4.56~节",
    "proof of Proposition~4.115, pp.~439--440": "命题~4.115 的证明，第~439--440~页",
    "Equation~(4.79)": "式~(4.79)",
    "Definitions~2.2--2.3": "定义~2.2--2.3",
    "Proposition~4.54 and Section~4.15": "命题~4.54 和第~4.15~节",
    "proof of Lemma~4.67": "引理~4.67 的证明",
    "pp.~474--475, ``Faithfulness''": "第~474--475~页，“忠实性”",
    "Example~4.138 and Definition~4.139": "例~4.138 和定义~4.139",
    "\\S1.3.2, Propositions~1--2": "\\S1.3.2，命题~1--2",
    "second argument for Lemma~1.5.16 and Exercise~1.5.17": "引理~1.5.16 的第二种论证及习题~1.5.17",
    "Proposition~4.136 and Section~4.54": "命题~4.136 和第~4.54~节",
    "Section~4.52": "第~4.52~节",
    "Proposition~4.14 and Section~2.6.1.4": "命题~4.14 和第~2.6.1.4~节",
    "Proposition~4.142 and Sections~4.55--4.56": "命题~4.142 和第~4.55--4.56~节",
    "Sections~4.8--4.11": "第~4.8--4.11~节",
    "Lemma~4.45 and Section~2.6.3": "引理~4.45 和第~2.6.3~节",
    "Lemma~4.47": "引理~4.47",
    "Lemma~2.124 and proof of Proposition~4.18, p.~324": "引理~2.124 和命题~4.18 的证明，第~324~页",
    "proof of Lemma~4.47, p.~347": "引理~4.47 的证明，第~347~页",
    "Section~D1, pp.~99--100": "第~D1~节，第~99--100~页",
    "Section~4.11": "第~4.11~节",
    "Proposition~4.11": "命题~4.11",
    "Sections~4.2 and~5.6": "第~4.2~节和第~5.6~节",
    "Theorem~5.29(1)--(2)": "定理~5.29(1)--(2)",
    "Lemma~6.101, proof, p.~639": "引理~6.101 的证明，第~639~页",
    "Lemmas~6.85(1) and~6.101": "引理~6.85(1) 和~6.101",
    "Definition~5.59 and Theorem~5.62": "定义~5.59 和定理~5.62",
    "\\S1.11, pp.~138--139": "\\S1.11，第~138--139~页",
    "Chapter~III, \\S1, pp.~365--367": "第~III~章，\\S1，第~365--367~页",
    "Lemma~53.22.3": "引理~53.22.3",
    "Proposition~2.10": "命题~2.10",
    "Theorem~5.15 and Remark~5.16": "定理~5.15 和注~5.16",
    "Lemma~53.22.5": "引理~53.22.5",
    "Lemma~6.125, pp.~669--670": "引理~6.125，第~669--670~页",
    "Theorem~1 and Remark~2": "定理~1 和注~2",
    "Corollaries~1 and~2": "推论~1 和~2",
    "Lemma~4.6 and Theorem~4.7": "引理~4.6 和定理~4.7",
    "Tag 00ZG": "标签 00ZG",
    "Appendix~2": "附录~2",
    "Section~3.4.3": "第~3.4.3~节",
    "Definition~7.1 and Lemmas~7.2 and~7.4": "定义~7.1 和引理~7.2 和~7.4",
    "\\S3.4.10, rule~(3)": "\\S3.4.10，规则~(3)",
    "Lemma~7.6": "引理~7.6",
    "Definition~3.25": "定义~3.25",
    "Section~3.2.1.2": "第~3.2.1.2~节",
    "Lemma~3.2 and Proposition~3.3": "引理~3.2 和命题~3.3",
    "\\S B.1, p.~99": "\\S B.1，第~99~页",
    "Lemma~5.1 and proof of Theorem~5.3": "引理~5.1 和定理~5.3 的证明",
    "Section~3.4.4, following Definition~3.58": "第~3.4.4~节，定义~3.58 之后",
    "Section~7.4 and Theorem~7.8": "第~7.4~节 和定理~7.8",
    "\\S3.4.3, p.~178": "\\S3.4.3，第~178~页",
    "Proposition~5.2": "命题~5.2",
    "(A.3)": "(A.3)",
    "Section~3.4.2": "第~3.4.2~节",
    "Lemma~6.1": "引理~6.1",
    "Proposition~2.1": "命题~2.1",
    "\\S4, (4.2), Propositions~4.1--4.2": "\\S4，(4.2)，命题~4.1--4.2",
    "Definitions~3.54--3.55": "定义~3.54--3.55",
    "p.~130, (17)--(26)": "第~130~页，(17)--(26)",
    "Definition~3.57 and following calculation": "定义~3.57 和随后的计算",
    "Lemma~10.2": "引理~10.2",
    "Section~3.4.11": "第~3.4.11~节",
    "Theorem~7.12": "定理~7.12",
    "\\S3.6.3, pp.~244--246": "\\S3.6.3，第~244--246~页",
    "Section~2.2 and Corollary~2.11": "第~2.2~节 和推论~2.11",
    "Lemma~II.2, (II.4), p.~2506, and Lemma~II.3, first assertion, p.~2507": "引理~II.2，(II.4)，第~2506~页及引理~II.3 的第一个断言，第~2507~页",
    "Covering Lemma~2, p.~249": "覆盖引理~2，第~249~页",
    "(8.12), p.~846": "(8.12)，第~846~页",
    "Proposition~8.18": "命题~8.18",
    "Theorem~3 and Appendix~III": "定理~3 和附录~III",
    "Definition~2.19 and Proposition~2.20(2)": "定义~2.19 和命题~2.20(2)",
    "Lemma~2.4": "引理~2.4",
    "proof of Proposition~8.18": "命题~8.18 的证明",
    "Definition~8.19": "定义~8.19",
    "Section~7": "第~7~节",
    "Definition~8.16": "定义~8.16",
    "\\S8.6, p.~855": "\\S8.6，第~855~页",
    "Section~2.1, Definition~5 and Proposition~3": "第~2.1~节，定义~5 和命题~3",
    "arXiv version, \\S2.2, (25)": "arXiv 版，\\S2.2，(25)",
}

CITE = re.compile(r"\\cite\[([^]]+)\](?=\{)")
EVENT = re.compile(
    r"\\begin\{(equation\*?|align\*?|gather\*?|multline\*?|alignat\*?|tikzpicture|tabular\*?|longtable)\}.*?\\end\{\1\}"
    r"|\\\[.*?\\\]|(?<!\\)\$.*?(?<!\\)\$|\\\(.*?\\\)"
    r"|\\Crefrange\{[^{}]*\}\{[^{}]*\}|\\hyperref\[[^]]+\]"
    r"|\\(?:ref|Cref|cref|eqref|label|pageref|cite)\*?(?:\[[^]]*\])?\{[^{}]+\}"
    r"|\\(?:addtocounter|setcounter)\{[^{}]+\}\{[^{}]+\}"
    r"|\\(?:stepcounter|refstepcounter|begin|end)\{[^}]+\}"
    r"|\\(?:inArtin|ixpair|href|hypertarget)\{[^{}]*\}\{[^{}]*\}"
    r"|\\(?:ixpage|ixhead|getpagerefnumber)\{[^{}]*\}"
    r"|\\(?:ixsubterm|ixterm|ixparent|hypertarget|phantomsection|footnotemark|footnotetext)\b"
    r"|\\(?:part|section|subsection|subsubsection|paragraph|caption|tableofcontents|qed|item|footnote|filbreak|par)\b",
    re.S,
)


def translate_markers(src):
    def locator(match):
        key = " ".join(match[1].split())
        if key not in LOCATORS:
            raise ValueError(f"Unreviewed reference locator in 0758: {key}")
        return r"\cite[" + LOCATORS[key] + "]"
    for en, zh in PREDICATES.items():
        src = src.replace(en, zh)
    return CITE.sub(locator, src)


def event_rows(src):
    """Compare all formula tokens in order with the surrounding references and counters."""
    return [[tuple(re.findall(r"\\[A-Za-z]+|\\.|[^\s]", m[0])) for m in EVENT.finditer(block)]
            for block in re.split(r"\n\s*\n", src.strip())]


def prepare(pa, a, pb, b):
    """Check the exact source and make reviewed changes visible to the common checker."""
    statement_aliases(pb)
    if pa.count(SOURCE) != 1 or pb.count(PINNED) != 1:
        raise ValueError("0758 Artin link or named destination rule changed")
    pa = pa.replace(SOURCE, PINNED)
    for header in pa, pb:
        for declaration in (r"\author{OpenAI}", r"\date{}", r"\renewcommand{\thepart}{\Roman{part}}",
                            r"\setcounter{tocdepth}{1}", r"\setcounter{secnumdepth}{3}"):
            if header.count(declaration) != 1:
                raise ValueError("0758 author, date or numbering changed")
    if pb.count(r"\title{综合算术上同调 I\\构造与 Riemann--Roch 定理}") != 1:
        raise ValueError("0758 title changed")
    for m in (r"\\Declare(?:MathSymbol|SymbolFont|FontShape|FontFamily).*\{(?:shasymbols|shacyr)\}.*",
              r"\\DeclareMathSymbol\{\\Sha\}.*", r"\\SetSymbolFont\{shasymbols\}.*",
              r"\\DeclareMathAlphabet\{\\mathscr\}.*"):
        if re.findall(m, pa) != re.findall(m, pb):
            raise ValueError("0758 math declaration changed")
    # The ctexart header places the equation rule before the font macros.
    fields = "\n".join(r"\newcommand{\%s}{\mathbf %s}" % (c, c) for c in "RQZC")
    eq = r"\numberwithin{equation}{section}"
    style = r"\theoremstyle{definition}"
    if any(src.count(value) != 1 for src in (pa, pb) for value in (fields, eq, style)):
        raise ValueError("0758 field or equation declaration changed")
    pb = pb.replace(eq, "").replace(style, style + "\n" + eq)
    for declaration in (RESERVE, r"\newcommand{\zhrefname}[2]{\crefname{#1}{#2}{#2}\Crefname{#1}{#2}{#2}}"):
        if pb.count(declaration) != 1:
            raise ValueError("0758 Chinese cross-reference format changed")
        pb = pb.replace(declaration, "")
    if a.count(WRAPPER) != 1 or b.count(r"\maketitle") != 1:
        raise ValueError("0758 title wrapper changed")
    a = a.replace(WRAPPER + "\n", "").replace(
        "\\pdfbookmark[1]{Title and abstract}{cover}\n",
        "\\pdfbookmark[1]{题名与摘要}{cover}\n\\maketitle\n")
    if not all(b.count(x) == 1 for x in (r"\pdfbookmark[1]{目录}{contentsmark}",
                                          r"\pdfbookmark[1]{题名与摘要}{cover}",
                                          r"\section{引言}\label{intro}")):
        raise ValueError("0758 front matter changed")
    for en, zh in (("Companion papers", "配套论文"), ("Other references", "其他参考文献")):
        if b.count(r"\textit{" + zh + "}") != 1:
            raise ValueError("0758 bibliography heading changed")
        a = a.replace(r"\textit{" + en + "}", r"\textit{" + zh + "}")
    begin = r"\begin{thebibliography}"
    running = "\\markboth{术语索引}{术语索引}\n"
    guard = "\\par}\n\\nopagebreak[4]\n译名《"
    if b.count(running) != 1 or b.count(guard) != 15:
        raise ValueError("0758 index header or bibliography page break changed")
    b = b.replace(running, "").replace(guard, "\\par}\n译名《")
    index = r"\label{index:terms}"
    for marker, title, prefix in ((index, "术语索引", False), (begin, "参考文献", True)):
        command = r"\addcontentsline{toc}{section}{" + title + "}"
        pair = command + "\n" + marker if prefix else marker + "\n" + command
        if b.count(pair) != 1 or b.count(command) != 1:
            raise ValueError("0758 contents target missing: " + title)
        b = b.replace(pair, marker)
    # Original index heads consume a full line. Put initials in the margin
    # while checking the exact \ixpair page suppression and every target.
    if a.count(INDEX_EN) != 1 or b.count(INDEX_ZH) != 1:
        raise ValueError("0758 index macros changed")
    a = a.replace(INDEX_EN, INDEX_ZH)
    reserve = "\\Needspace{24\\baselineskip}\n我们还可以确定上同调对象。"
    if b.count(reserve) != 1:
        raise ValueError("0758 heading reserve changed")
    b = b.replace(reserve, "我们还可以确定上同调对象。")
    a = translate_markers(a)
    figures = figure_tokens(a)
    if len(figures) != 26 or figures != figure_tokens(b):
        raise ValueError("0758 TikZ token mismatch")
    left, right = (s.split(begin, 1)[0] for s in (a, b))
    check_index(left, right)
    index_titles(right)
    for key in ("thm:simultaneous", "int:zero-level", "cr:contact-estimate", "ix:projections-widths"):
        if not re.search(r"第~?\\ref\{" + re.escape(key) + r"\}~小节", right):
            raise ValueError("0758 subsection sign or target changed: " + key)
    ea, eb = map(event_rows, (left, right))
    if ea != eb:
        i = next((i for i, (x, y) in enumerate(zip(ea, eb), 1) if x != y),
                 min(len(ea), len(eb)) + 1)
        raise ValueError(f"0758 event mismatch in paragraph {i}")
    page = r"\newcommand{\ixpage}[1]{\hyperref[#1]{\pageref*{#1}}}"
    for source in (left, right):
        if source.count(page) != 1:
            raise ValueError("0758 index link macro changed")
        index_targets(source)
    a, b = (s.replace(page, r"\newcommand{\ixpage}[1]{}") for s in (a, b))
    b = verify_titles(a, b)
    return pa, a, pb, b


def panel_titles(block):
    """The two labels of this loop are in the list, not the node body."""
    values = re.findall(r"\\foreach\s+\\panel/\\titletext\s+in\s+\{([^{}]*)\}", block)
    return (values == ["0/成对求值,5.5/移动锚点"]
            and block.count(r"\titletext") == 2
            and block.count(r"\node[text=linkink] at (0,2.26) {\titletext};") == 1)


def index_titles(src):
    """All 187 terms and ten parent headings need Chinese wording."""
    if src.count(r"\ixhead{A}") != 1:
        raise ValueError("0758 missing index start")
    body = src.split(r"\ixhead{A}")[1].split(r"\end{multicols}")[0]
    entries = re.findall(r"\\ix(?:parent|term|subterm)\{([^\n]*)", body)
    if len(entries) != 197 or any(not re.search(r"[\u4e00-\u9fff]", title.split("}{", 1)[0])
                                  for title in entries):
        raise ValueError("0758 missing Chinese index title")


def index_targets(src):
    index = src.split(r"\begin{multicols}")[-1].split(r"\end{multicols}")[0]
    labels = set(re.findall(r"\\label\{([^}]+)\}", src))
    pages = re.findall(r"\\ixpage\{([^}]+)\}", index)
    pairs = re.findall(r"\\ixpair\{([^}]+)\}\{([^}]+)\}", index)
    targets = set(pages) | {k for pair in pairs for k in pair}
    if len(pages) != 186 or len(pairs) != 28 or not targets <= labels:
        raise ValueError("0758 missing index page, pair or referenced label")
    return targets


def verify_titles(a, b):
    """Keep original bibliography and check both titles in compound entries."""
    pattern = r"(?m)^\\bibitem(?:\[[^]]*\])?\{([^}]+)\}"
    def refs(src):
        return re.split(pattern, src.split(r"\begin{thebibliography}")[1])[1:]
    en, zh = refs(a), refs(b)
    if len(en) != 186 or en[::2] != zh[::2]:
        raise ValueError("0758 bibliography keys changed")
    line = re.compile(r"(?m)^译名《([^》\n]+)》。(?:(载于|另见)《([^》\n]+)》。)?([^\n]*)$")
    def math(src):
        return [re.findall(r"\\[A-Za-z]+|\\.|[^\s]", m[0])
                for m in re.finditer(r"(?<!\\)\$.*?(?<!\\)\$|\\\(.*?\\\)", src, re.S)]
    for key, x, y in zip(en[::2], en[1::2], zh[1::2]):
        found = line.findall(y)
        if len(found) != 1 or line.sub("", y).split() != x.split():
            raise ValueError("0758 original bibliography altered: " + key)
        title, conjunction, work, note = found[0]
        kind = "载于" if key in ("CCMWeil", "CCStrategy", "Kedlaya", "crPrest", "AnTate") else ""
        if (kind != conjunction or not re.search(r"[\u4e00-\u9fff]", title)
                or (kind and not re.search(r"[\u4e00-\u9fff]", work))
                or math(title + " " + work) != math(x) or re.search(r"[\\$]", note)):
            raise ValueError("0758 Chinese title or title math changed: " + key)
    # The shared checker expects just the first title on its own line.
    return line.sub(lambda m: "译名《" + m[1] + "》。", b)
