"""Structural checks for the 25 December edition of paper 0760."""
import re

from artin_interpolation import WRAPPER
from bsd_equivariant import check_index, figure_tokens, statement_aliases

LINKS = {
    "\\newcommand{\\inArtin}[2]{\\href{../Artin-holomorphy-and-positive-interpolation-December-25-2026/paper.pdf\\##1.#2}{#2}}": "\\newcommand{\\inArtin}[2]{\\href{https://raw.githubusercontent.com/openai/math/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Artin-holomorphy-and-positive-interpolation-December-25-2026/paper.pdf\\#nameddest=#1.#2}{#2}}",
    "\\newcommand{\\inConstruction}[2]{\\href{../Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/paper.pdf\\##1.#2}{#2}}": "\\newcommand{\\inConstruction}[2]{\\href{https://raw.githubusercontent.com/openai/math/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/paper.pdf\\#nameddest=#1.#2}{#2}}",
    "\\newcommand{\\inComparison}[2]{\\href{../Synthetic-arithmetic-cohomology-II-Comparison-to-Galois-cohomology-December-25-2026/paper.pdf\\##1.#2}{#2}}": "\\newcommand{\\inComparison}[2]{\\href{https://raw.githubusercontent.com/openai/math/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-II-Comparison-to-Galois-cohomology-December-25-2026/paper.pdf\\#nameddest=#1.#2}{#2}}",
    "\\newcommand{\\inElliptic}[2]{\\href{../The-strong-Birch-and-Swinnerton-Dyer-conjecture-for-elliptic-curves-over-Q-December-25-2026/paper.pdf\\##1.#2}{#2}}": "\\newcommand{\\inElliptic}[2]{\\href{https://raw.githubusercontent.com/openai/math/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-strong-Birch-and-Swinnerton-Dyer-conjecture-for-elliptic-curves-over-Q-December-25-2026/paper.pdf\\#nameddest=#1.#2}{#2}}",
    "\\newcommand{\\inLFunctions}[2]{\\href{../Synthetic-arithmetic-cohomology-IV-L-functions-of-abelian-varieties-December-25-2026/paper.pdf\\##1.#2}{#2}}": "\\newcommand{\\inLFunctions}[2]{\\href{https://raw.githubusercontent.com/openai/math/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-IV-L-functions-of-abelian-varieties-December-25-2026/paper.pdf\\#nameddest=#1.#2}{#2}}"
}
RESERVE = "\\newcommand{\\reservehead}[1]{\n  \\AtBeginEnvironment{#1}{\\crefalias{theorem}{#1}}\n  \\BeforeBeginEnvironment{#1}{\\ReserveHeading{3.5\\baselineskip}}}"
PREDICATES = {
    "\\text{at}": "\\text{其中取}",
    "\\text{ harmonic}": "\\text{ 调和}",
    "{Lie coordinate on $E$}": "{$E$ 上的 Lie 坐标}",
    "{log norm}": "{范数的对数}",
    "\\quad\\text{with}\\quad": "\\quad\\text{满足}\\quad",
    "\\text{in}": "\\text{成立于}",
    "\\text{in }R .": "\\text{成立于 }R .",
    "\\text{cancellation map}": "\\text{相消映射}",
    "\\text{fixed-lift map}": "\\text{不动提升映射}",
    "{\\small cycle $w$}": "{\\small 闭链 $w$}",
    "{\\small $P_Z\\epsilon$ in Lie coordinates}": "{\\small Lie 坐标下的 $P_Z\\epsilon$}",
    "\\text{ on }i}": "\\text{ 位于 }i}",
    "\\text{even}": "\\text{为偶数}",
    "\\text{odd}": "\\text{为奇数}",
    "\\text{in } H^2B(m)": "\\text{成立于 } H^2B(m)",
    "y\\ \\text{by}\\ \\bar y": "y\\ \\text{换为}\\ \\bar y",
    "g\\ \\text{by}\\ g\\sigma": "g\\ \\text{换为}\\ g\\sigma",
    "\\text{word at }D": "D\\text{ 处的字}",
    "E_i(t,g)>0\\text{ for some }g": "E_i(t,g)>0\\text{ 对某个 }g\\text{ 成立}",
    "\\text{if }i=x": "\\text{若 }i=x",
    "\\text{if }i=y": "\\text{若 }i=y",
    "\\text{in } R^\\circ": "\\text{成立于 } R^\\circ",
    "\\text{everywhere}": "\\text{在各处}",
    "\\text{off the peak region}": "\\text{在峰值区域之外}",
    "\\text{path}\\longmapsto": "\\text{路径}\\longmapsto",
    "\\text{Initial depth }": "\\text{起始深度 }",
    "\\text{Terminal depth }": "\\text{终止深度 }",
    "\\text{same disk}": "\\text{同一圆盘}",
    "j\\text{ over } y_t": "j\\text{ 位于 } y_t\\text{ 上方}",
    "j\\text{ over }y_t": "j\\text{ 位于 }y_t\\text{ 上方}",
    "{\\small outward}": "{\\small 去程}",
    "{\\small return}": "{\\small 回程}",
    "{\\small prefix}": "{\\small 前缀}",
    "{\\small continuation}": "{\\small 延拓}",
    "{\\small cutoff reduction}": "{\\small 降低截断值}",
    "\\mathrm{constant}": "\\text{常值延拓}",
    "\\text{ wide}": "\\text{ 为宽扭曲}",
    "\\text{in }\\mathcal S,": "\\text{在 }\\mathcal S\\text{ 中},",
    "\\text{for primary transport}": "\\text{用于主系统的传输}",
    "\\text{for dual transport}": "\\text{用于对偶系统的传输}",
    "\\text{to color }": "\\text{分给颜色 }",
    "\\text{every prime }": "\\text{每个素数 }",
    "\\text{bands}": "\\text{各带}",
    "node[right] {source}": "node[right] {源}",
    "node[right] {target}": "node[right] {目标}",
    "\\text{ of color }": "\\text{ 的颜色为 }",
    "\\qquad\\text{with}\\qquad F_{-1}": "\\qquad\\text{与}\\qquad F_{-1}",
    "\\text{root pin duration}": "\\text{根钉扎的持续时间}",
    "{\\rm active\\ leaf}": "\\text{为活跃叶}",
    "{\\rm spectator}": "\\text{为附加轴}",
    "\\text{thickness in $i$ units}": "\\text{以 $i$ 为单位的厚度}",
    "T\\text{ on }I}": "T\\text{ 在 }I\\text{ 上}}",
    "\\text{in }\\operatorname{Pro}(\\mathcal A).": "\\text{在 }\\operatorname{Pro}(\\mathcal A)\\text{ 中}.",
    "\\text{whenever } \\Re z=-1/2,\\quad\\zeta(1+z)=0.": "\\text{只要 } \\Re z=-1/2,\\quad\\zeta(1+z)=0.",
    "\\text{thickness in \\(j\\)-units}": "\\text{以 \\(j\\) 为单位的厚度}",
    "\\nu\\ {\\rm on}\\ i}": "\\nu\\ \\text{位于}\\ i}",
    "\\text{(\\cite[Definition~55.5]{III}).}": "\\text{（\\cite[定义~55.5]{III}）.}",
    "\\text{string row}": "\\text{串所成的行}",
    "\\text{piece rows}": "\\text{各片所成的行}",
    "\\text{adjacent-overlap rows}": "\\text{相邻片的重叠部分所成的行}",
    "\\text{window height}": "\\text{窗口高度}",
    "\\text{cutoff}": "\\text{截断值}",
    "\\text{frequency}": "\\text{频率}",
    "\\text{width}": "\\text{宽度}",
    "\\text{pole/depth}": "\\text{极点阶数/深度}",
    "\\text{displayed}": "\\text{标示值}",
    "\\text{physical}": "\\text{物理值}",
    "\\text{to deduce }": "\\text{由此推出 }",
    "\\text{height}": "\\text{高度}",
    "\\text{interval of offsets}": "\\text{偏移量区间}",
    "\\text{inner}": "\\text{内侧}",
    "\\text{outer}": "\\text{外侧}",
    "\\text{if }h<0": "\\text{若 }h<0",
    "\\text{if }h>0": "\\text{若 }h>0",
    "i\\ {\\rm active}}": "i\\ \\text{活跃}}",
    "i\\ {\\rm inactive}}": "i\\ \\text{不活跃}}",
    "{The strip is $\\alpha\\le u_r-u_j\\le\\beta$,\n     with $[\\alpha,\\beta]=[1.7,2.9]$. In column $n$ the\n     shaded strip meets the three outlined boxes.\n     A tail observation reads all columns from a\n     sufficiently large $n$ onwards.}": "{带状区域为 $\\alpha\\le u_r-u_j\\le\\beta$，\n     其中 $[\\alpha,\\beta]=[1.7,2.9]$。在第 $n$ 列中，\n     阴影带与用粗线框出的三个盒子相交。\n     尾部观测从充分大的 $n$ 开始，读出第 $n$ 列及其后各列。}",
    "{\\rm lists}": "{\\text{列表}}",
    "{\\rm target\\ support}": "{\\text{目标支集}}",
    "\\text{in }\\mathsf G.": "\\text{在 }\\mathsf G\\text{ 中}.",
    "\\text{input}": "\\text{输入}",
    "\\text{switch 1}": "\\text{切换一}",
    "\\text{switch 2}": "\\text{切换二}",
    "\\text{switch 3}": "\\text{切换三}",
    "\\text{final return}": "\\text{最后返回}",
    "\\text{root time}": "\\text{根的时刻}",
    "\\text{center time}": "\\text{中心时刻}",
    "\\text{parameter}": "\\text{参数}",
    "\\text{if }d>D(r+1,j)": "\\text{若 }d>D(r+1,j)",
    "\\text{the cell summand of }K_s(I_k)": "K_s(I_k)\\text{ 的单元直和项}",
    "\\text{the paired copies of }\\bigoplus_{k\\ge0}H_k": "\\bigoplus_{k\\ge0}H_k\\text{ 的配对副本}",
    "\\text{formal meromorphic cochains}": "\\text{形式亚纯上链}",
    "\\text{Betti and finite Laurent cochains}": "\\text{Betti 上链与有限素位 Laurent 上链}",
    "\\text{compact residue cochains}": "\\text{紧留数上链}",
    "\\text{in fiber degree }k": "\\text{在纤维次数 }k\\text{ 上}",
    "node[tag]{compact support}": "node[tag]{紧支撑}",
    "node[tag]{Selmer comparison}": "node[tag]{Selmer 比较}",
    "node[tag]{period jets}": "node[tag]{周期喷射}",
    "\\int_{\\rm rectangle}": "\\int_{\\text{矩形}}",
    "\\text{on }\\prod_i G_i": "\\text{在 }\\prod_i G_i\\text{ 上}",
    "node[right] {wall}": "node[right] {壁}",
    "node[right] {terminal box}": "node[right] {末端盒}",
    "\\text{in }\\operatorname{Pro}(B).": "\\text{在 }\\operatorname{Pro}(B)\\text{ 中}.",
    "\\text{at compact depth zero}": "\\text{紧支撑深度为零时}",
    "\\text{at positive compact depths}": "\\text{紧支撑深度为正时}",
    "\\text{physical cutoff}": "\\text{物理截断值}",
    "\\text{local stage}": "\\text{局部阶段}",
    "\\text{slabs retained with Lie}": "\\text{与 Lie 一同保留的频率层}",
    "\\text{global residue stage}": "\\text{整体留数阶段}",
    "\\text{early part of stage zero}": "\\text{阶段零的前段}",
    "\\text{stage zero}": "\\text{阶段零}",
    "\\text{in } R(u).": "\\text{在 } R(u)\\text{ 中}.",
    "\\text{shallow disk}": "\\text{浅层圆盘}",
    "\\text{two-term model}": "\\text{两项模型}",
    "\\text{unipotent pairing blocks}": "\\text{幺幂配对块}",
    "\\text{original differential}": "\\text{原微分}",
    "\\text{prescribed Betti lift}": "\\text{指定的 Betti 提升}",
    "\\text{invariant lifts away from }p": "p\\text{ 之外的不变提升}",
    "\\text{Frobenius-fixed column on the finite boundary at }p": "p\\text{ 处有限边界上的 Frobenius 不动列}",
    "\\text{otherwise}": "\\text{其他情形}",
    "\\xrightarrow{\\ \\mathrm{marks}\\ }": "\\xrightarrow{\\ \\text{标记}\\ }",
    "\\text{in }\\mathsf Q": "\\text{在 }\\mathsf Q\\text{ 中}",
    "\\xrightarrow{\\ \\mathrm{difference}\\ }": "\\xrightarrow{\\ \\text{差}\\ }",
    "\\xrightarrow{\\mathrm{difference}}": "\\xrightarrow{\\text{差}}",
    "\\text{if}": "\\text{若}",
    "\\text{in }\\mathsf I\\mathsf P\\mathcal A": "\\text{在 }\\mathsf I\\mathsf P\\mathcal A\\text{ 中}",
    "\\text{in }\\mathsf P\\mathcal A": "\\text{在 }\\mathsf P\\mathcal A\\text{ 中}",
    "\\text{in }\\mathsf P\\mathsf P\\mathcal A": "\\text{在 }\\mathsf P\\mathsf P\\mathcal A\\text{ 中}",
    "\\text{marks}": "\\text{标记}",
    "\\text{ finite}": "\\text{ 有限}",
    "\\text{target mask}": "\\text{目标掩模}",
    "\\text{source center}": "\\text{源中心}",
    "\\text{target center}": "\\text{目标中心}",
    "\\text{hence}": "\\text{因此}",
    "{inactive coordinate}": "{不活跃坐标}",
    "\\text{on primary factors}": "\\text{（主因子）}",
    "\\text{on dual factors}": "\\text{（对偶因子）}",
    "\\text{for both signs}": "\\text{对两种符号均成立}",
    "{\\rm target}": "{\\text{目标}}",
    "{\\rm source}": "{\\text{源}}",
    "{\\rm intermediate}": "{\\text{中间}}",
    "{\\rm pole}": "{\\text{极点}}",
    "{\\rm base}": "{\\text{基准}}",
    "{\\rm high}": "{\\text{高}}",
    "\\text{ of signs}": "\\text{ 的符号}",
    "\\text{transport on }xy": "xy\\text{ 上的传输}",
    "\\text{ on }D_i": "\\text{ 在 }D_i\\text{ 上}",
    "\\text{ on }D\\}": "\\text{ 在 }D\\text{ 上}\\}",
    "\\text{if $X$ is a cell unmarked on $C$ and $T$ misses $C$}": "\\text{若单元 $X$ 在 $C$ 上无标记且 $T$ 避开 $C$}",
    "\\text{if $X$ is a cell unmarked on $A$ and $T$ misses $A$}": "\\text{若单元 $X$ 在 $A$ 上无标记且 $T$ 避开 $A$}",
    "\\qquad\\text{with}\\qquad\n \\varepsilon_B": "\\qquad\\text{满足}\\qquad\n \\varepsilon_B",
    "\\text{on }ij,D_i": "\\text{在 }ij,D_i\\text{ 上}",
    "\\text{ on }ca": "\\text{ 在 }ca\\text{ 上}",
    "\\hbox{on }D_i": "\\hbox{在 }D_i\\hbox{ 上}",
    "\\text{lists of }x,y,z": "x,y,z\\text{ 所在的列表}",
    "\\text{last edge}": "\\text{最后一条边}",
    "\\text{sheaf simplex}": "\\text{层单形}",
    "\\text{over }D_{AB}": "\\text{在 }D_{AB}\\text{ 上}",
    "\\text{over }D_{CA}": "\\text{在 }D_{CA}\\text{ 上}",
    "\\bigoplus_{\\mathrm{marks}}": "\\bigoplus_{\\text{标记}}",
    "\\text{uncut enlarged sections}": "\\text{未经截切的加宽截面}",
    "\\text{enlarged star sections}": "\\text{加宽的星形截面}",
    "\\text{original star sections}": "\\text{原星形截面}",
    "\\text{on output depths through }M": "\\text{在不超过 }M\\text{ 的输出深度上}",
    "D(\\mathrm{marks})": "D(\\text{标记})",
    "\\text{constant}": "\\text{常数}",
    "\\mathrm{reading}": "\\text{读数}",
    "\\text{vector}": "\\text{向量}",
    "\\text{side length}": "\\text{边长}",
    "\\text{upper bound on log-radius in bits}": "\\text{对数半径上界（比特）}",
    "\\text{satisfies}": "\\text{满足}",
    "{Local Lie coordinates}": "{局部 Lie 坐标}",
    "{Loop of arithmetic paths}": "{算术路径构成的闭路}",
    "node[note,below] {marked path}": "node[note,below] {带标记路径}",
    "{restore $n$ factors from the twist\\\\and one from $\\det H_1(E)$}": "{从扭曲补回 $n$ 个因子\\\\从 $\\det H_1(E)$ 再补回一个}",
    "{polarization and rotation}": "{极化与旋转}",
    "\\text{in planar density}": "\\text{在平面密度意义下}"
}
LOCATORS = {
    "Section~1, Conjectures~(A) and~(B)": "第~1~节，猜想~(A) 和~(B)",
    "Theorem~1.1": "定理~1.1",
    "Definition~\\inComparison{theorem}{58.8}": "定义~\\inComparison{theorem}{58.8}",
    "Proposition~15.21": "命题~15.21",
    "Theorem~\\inElliptic{theorem}{1.4}": "定理~\\inElliptic{theorem}{1.4}",
    "Theorem~\\inLFunctions{theorem}{26.3}": "定理~\\inLFunctions{theorem}{26.3}",
    "(1.2)": "(1.2)",
    "Ch.~V, (2.1)": "第~V~章，(2.1)",
    "Theorem~A": "定理~A",
    "Section~10": "第~10~节",
    "\\S2.1": "\\S2.1",
    "Theorem~1.1 and Corollary~1.2": "定理~1.1 和推论~1.2",
    "Section~1": "第~1~节",
    "Theorem~1.1(i)": "定理~1.1(i)",
    "Sections~6.1.1--6.1.2": "第~6.1.1--6.1.2~节",
    "Lemma~23.6": "引理~23.6",
    "Theorem~2": "定理~2",
    "Proposition~7": "命题~7",
    "Theorem~1": "定理~1",
    "Definition~58.8": "定义~58.8",
    "Proposition~58.9": "命题~58.9",
    "Theorem~1.4": "定理~1.4",
    "Proposition~9.8": "命题~9.8",
    "Chapter~IV, Section~3, Proposition~14": "第~IV~章，第~3~节，命题~14",
    "Proposition~11.14": "命题~11.14",
    "Section~11": "第~11~节",
    "Definition~11.6": "定义~11.6",
    "Definition~6.3": "定义~6.3",
    "Definition~11.7": "定义~11.7",
    "Proposition~11.17": "命题~11.17",
    "Theorem~9.15": "定理~9.15",
    "Corollary~8.13": "推论~8.13",
    "Theorem~25.11": "定理~25.11",
    "Theorem~12.3": "定理~12.3",
    "Definition~11.2": "定义~11.2",
    "Definition~11.5": "定义~11.5",
    "Proposition~2.5": "命题~2.5",
    "Theorem~5.3": "定理~5.3",
    "Section~3.2": "第~3.2~节",
    "Theorem~10.6": "定理~10.6",
    "Corollary~11.20": "推论~11.20",
    "Theorem~11.23": "定理~11.23",
    "Lemma~11.25": "引理~11.25",
    "Lemma~11.19": "引理~11.19",
    "Lemma~6.4": "引理~6.4",
    "Proposition~4.4.6": "命题~4.4.6",
    "Corollary~54.13": "推论~54.13",
    "Theorem~14.6": "定理~14.6",
    "Theorem~53.1": "定理~53.1",
    "Lemma~8.4": "引理~8.4",
    "Definition~9.2": "定义~9.2",
    "Lemma~55.3": "引理~55.3",
    "Proposition~14.9": "命题~14.9",
    "Proposition~2.4": "命题~2.4",
    "Lemma~2.5": "引理~2.5",
    "Proposition~4.2": "命题~4.2",
    "Proposition~46.1": "命题~46.1",
    "Proposition~31.4": "命题~31.4",
    "Proposition~47.6": "命题~47.6",
    "Theorem~5.13": "定理~5.13",
    "Lemma~50.1": "引理~50.1",
    "Propositions~11.17 and~11.18": "命题~11.17 和~11.18",
    "Lemma~12.2": "引理~12.2",
    "Section~27": "第~27~节",
    "Lemma~11.21": "引理~11.21",
    "Lemma~9.7": "引理~9.7",
    "Section~6": "第~6~节",
    "Lemma~55.3(3)": "引理~55.3(3)",
    "Definition~55.2": "定义~55.2",
    "Section~9": "第~9~节",
    "Lemma~11.16": "引理~11.16",
    "Proposition~11.18": "命题~11.18",
    "Definition~5.4": "定义~5.4",
    "Section~5": "第~5~节",
    "proof of Theorem~2.1": "定理~2.1 的证明",
    "Section~55.2": "第~55.2~节",
    "Lemma~56.1": "引理~56.1",
    "Proposition~55.8": "命题~55.8",
    "Section~55": "第~55~节",
    "Lemma~55.3(1)": "引理~55.3(1)",
    "Section~13": "第~13~节",
    "Definition~12.1": "定义~12.1",
    "Definition~13.2": "定义~13.2",
    "Theorem~13.7": "定理~13.7",
    "Lemma~13.6": "引理~13.6",
    "Definition~13.3": "定义~13.3",
    "Lemma~12.3": "引理~12.3",
    "Lemma~13.4": "引理~13.4",
    "Section~2": "第~2~节",
    "Lemma~12.6": "引理~12.6",
    "Theorem~13.1": "定理~13.1",
    "Lemma~5.1": "引理~5.1",
    "Chapter~I, Theorem~4.10(c)": "第~I~章，定理~4.10(c)",
    "Theorem~54.6": "定理~54.6",
    "Corollary~56.1": "推论~56.1",
    "p.~1": "第~1~页",
    "Lemma~1": "引理~1",
    "Definition~9.4": "定义~9.4",
    "Definitions~11.2, 11.5 and~11.7": "定义~11.2，11.5 和~11.7",
    "Theorem~10.4": "定理~10.4",
    "Lemma~11.27": "引理~11.27",
    "Lemma~11.9": "引理~11.9",
    "Proposition~11.13": "命题~11.13",
    "Lemma~8.11": "引理~8.11",
    "Proposition~54.9": "命题~54.9",
    "Proposition~47.4": "命题~47.4",
    "Proposition~4.6": "命题~4.6",
    "Section~3": "第~3~节",
    "Theorem~2.1": "定理~2.1",
    "Lemma~66.4": "引理~66.4",
    "Lemma~56.3": "引理~56.3",
    "Lemma~62.8": "引理~62.8",
    "Lemma~4.4": "引理~4.4",
    "\\S3.2": "\\S3.2",
    "Proposition~54.12": "命题~54.12",
    "Section~4": "第~4~节",
    "Proposition~47.9": "命题~47.9",
    "Proposition~4.10": "命题~4.10",
    "Theorem~65.2": "定理~65.2",
    "(58.8)": "(58.8)",
    "Theorem~59.1": "定理~59.1",
    "Theorem~66.5": "定理~66.5",
    "Theorem~67.1": "定理~67.1",
    "Section~2.1": "第~2.1~节",
    "Section~61": "第~61~节",
    "Theorem~5.2": "定理~5.2",
    "Corollary~14.3(2)": "推论~14.3(2)",
    "Theorem~19.2": "定理~19.2",
    "Corollary~32.5": "推论~32.5",
    "\\S2, Theorem~2.1": "\\S2，定理~2.1",
    "Theorems~1.9, 1.10 and 1.17": "定理~1.9，1.10 和~1.17",
    "Theorem~\\inComparison{theorem}{7.13}": "定理~\\inComparison{theorem}{7.13}",
    "Theorem~\\inComparison{theorem}{7.10}": "定理~\\inComparison{theorem}{7.10}",
    "Corollary~\\inElliptic{theorem}{2.14}": "推论~\\inElliptic{theorem}{2.14}",
    "\\S\\inElliptic{section}{16}": "\\S\\inElliptic{section}{16}",
    "(\\inElliptic{equation}{16.5})": "(\\inElliptic{equation}{16.5})",
    "Proposition~\\inElliptic{theorem}{17.2}": "命题~\\inElliptic{theorem}{17.2}",
    "Theorem~\\inElliptic{theorem}{17.8}": "定理~\\inElliptic{theorem}{17.8}",
    "Theorems~12.5(3),(4) and~13.4(3)": "定理~12.5(3),(4) 和~13.4(3)",
    "Theorem~\\inElliptic{theorem}{1.7}": "定理~\\inElliptic{theorem}{1.7}",
    "Lemma~\\inElliptic{theorem}{18.1}": "引理~\\inElliptic{theorem}{18.1}",
    "Corollary~\\inElliptic{theorem}{15.7}": "推论~\\inElliptic{theorem}{15.7}",
    "Theorem~\\inElliptic{theorem}{1.8}": "定理~\\inElliptic{theorem}{1.8}",
    "Corollary~\\inElliptic{theorem}{18.3} and \\S\\inElliptic{subsection}{18.5}": "推论~\\inElliptic{theorem}{18.3} 和~\\S\\inElliptic{subsection}{18.5}",
    "Corollary~\\inElliptic{theorem}{20.2} and \\S\\inElliptic{subsection}{20.3}": "推论~\\inElliptic{theorem}{20.2} 和~\\S\\inElliptic{subsection}{20.3}",
    "Corollaries~\\inLFunctions{theorem}{32.5} and~\\inLFunctions{theorem}{32.6}": "推论~\\inLFunctions{theorem}{32.5} 和~\\inLFunctions{theorem}{32.6}",
    "\\S1, p.~81": "\\S1，第~81~页",
    "\\S1, p.~420": "\\S1，第~420~页",
    "Definition~2.8 and Theorem~2.9": "定义~2.8 和定理~2.9",
    "\\S3.3 and Proposition~3.4": "\\S3.3 和命题~3.4",
    "\\S4.1, (4.1.1)": "\\S4.1，(4.1.1)",
    "Theorem~1.1 and p.~6": "定理~1.1 和第~6~页",
    "Corollary~\\inArtin{thm}{6.5}": "推论~\\inArtin{thm}{6.5}",
    "Theorems~\\inComparison{theorem}{7.13} and~\\inComparison{theorem}{65.2}": "定理~\\inComparison{theorem}{7.13} 和~\\inComparison{theorem}{65.2}",
    "\\S8.4": "\\S8.4",
    "Proposition~C.12": "命题~C.12",
    "(10.1.3), (10.1.6)--(10.1.8)": "(10.1.3)，(10.1.6)--(10.1.8)",
    "(10.1.6.2)": "(10.1.6.2)",
    "(4.1.1)": "(4.1.1)",
    "Corollary~3.8.4": "推论~3.8.4",
    "Example~3.10.1": "例~3.10.1",
    "\\S3.3, Theorems~1 and~2": "\\S3.3，定理~1 和~2",
    "Theorem~5.2(i)": "定理~5.2(i)",
    "Lemma~B.1.4(i) and Remark~B.1.5": "引理~B.1.4(i) 和注~B.1.5",
    "\\S3.2, p.~522": "\\S3.2，第~522~页",
    "p.~182": "第~182~页",
    "\\S2.2": "\\S2.2",
    "Theorem~7.10": "定理~7.10",
    "Theorem~2.12": "定理~2.12",
    "Theorems~53.1 and~54.6": "定理~53.1 和~54.6",
    "Theorem~53.1(1)": "定理~53.1(1)",
    "Theorem~39.2": "定理~39.2",
    "Theorem~23.4": "定理~23.4",
    "Definitions~3.1, 3.2 and~5.4": "定义~3.1，3.2 和~5.4",
    "Definition~11.12": "定义~11.12",
    "Definition~11.10": "定义~11.10",
    "Definition~11.15": "定义~11.15",
    "Definition~8.3": "定义~8.3",
    "Definitions~9.2 and~9.4": "定义~9.2 和~9.4",
    "Theorem~6.5 and Corollary~6.8": "定理~6.5 和推论~6.8",
    "Proposition~5.20 and Corollary~5.21": "命题~5.20 和推论~5.21",
    "Proposition~6.11(2) and Corollary~6.12": "命题~6.11(2) 和推论~6.12",
    "Corollary~6.20": "推论~6.20",
    "4.2.5--4.2.6.2": "4.2.5--4.2.6.2",
    "(3.1)": "(3.1)",
    "\\S2.5.4": "\\S2.5.4",
    "\\S\\S3.4--3.6": "\\S\\S3.4--3.6",
    "\\S1.3": "\\S1.3",
    "8.3.8--9": "8.3.8--9",
    "Proposition~4.10 and Remark~4.11": "命题~4.10 和注~4.11",
    "\\S3.4": "\\S3.4",
    "2.3.5": "2.3.5",
    "Proposition~8.3.9": "命题~8.3.9",
    "Theorem~2.3.5": "定理~2.3.5",
    "(8.1.24)--(8.1.26)": "(8.1.24)--(8.1.26)",
    "\\S1.2.1": "\\S1.2.1",
    "Theorem~8.2 and Remark~8.5": "定理~8.2 和注~8.5",
    "\\S3.1": "\\S3.1",
    "Lemma~6.2.3.2, Theorem~6.2.3.6 and Definition~6.2.3.9": "引理~6.2.3.2，定理~6.2.3.6 和定义~6.2.3.9",
    "Theorems~(4.1), (4.4)": "定理~(4.1)，(4.4)",
    "(2.9)": "(2.9)",
    "Theorem~6.4 and Corollary~6.5": "定理~6.4 和推论~6.5",
    "\\S3 and Theorem~5.5": "\\S3 和定理~5.5",
    "(2.9)--(2.12)": "(2.9)--(2.12)",
    "\\S4.1": "\\S4.1",
    "Theorem~(5.1)": "定理~(5.1)",
    "Proposition~3.10 and Lemma~3.10.2": "命题~3.10 和引理~3.10.2",
    "Theorem~40.3": "定理~40.3",
    "Theorem~9.3.5": "定理~9.3.5",
    "Theorem~9.2.10": "定理~9.2.10",
    "Theorem~14.1.1(2),(5)": "定理~14.1.1(2),(5)",
    "Notation~5.1": "记号~5.1",
    "Theorem~5.6": "定理~5.6",
    "Notation~5.1 and Proposition~5.3": "记号~5.1 和命题~5.3",
    "Theorem~42.1": "定理~42.1",
    "Theorem~41.3": "定理~41.3",
    "Lemma~37.1": "引理~37.1",
    "Lemma~3.4(iii) and Theorem~3.7": "引理~3.4(iii) 和定理~3.7",
    "Theorem~42.5": "定理~42.5",
    "Theorems~38.5 and~27.8": "定理~38.5 和~27.8",
    "Lemma~43.5": "引理~43.5",
    "Theorem~43.10": "定理~43.10",
    "Lemma~27.5": "引理~27.5",
    "Theorem~43.14": "定理~43.14",
    "Corollary~43.15": "推论~43.15",
    "Theorem~43.17": "定理~43.17",
    "Theorem~38.5": "定理~38.5",
    "Proposition~43.19": "命题~43.19",
    "Theorem~43.21": "定理~43.21",
    "Proposition~30.6": "命题~30.6",
    "\\S5.2.1": "\\S5.2.1",
    "\\S30": "\\S30",
    "\\S2, (1), p.~262": "\\S2，(1)，第~262~页",
    "Lemma~30.8": "引理~30.8",
    "Remark~3.1": "注~3.1",
    "p.~488 and \\S2.3": "第~488~页和~\\S2.3",
    "Theorem~45.2": "定理~45.2",
    "Lemma~30.4": "引理~30.4",
    "Lemma~45.3": "引理~45.3",
    "Proposition~26.1": "命题~26.1",
    "Proposition~30.10": "命题~30.10",
    "Lemma~29.1": "引理~29.1",
    "Theorem~25.11(iii)": "定理~25.11(iii)",
    "Theorem~25.11(iv)": "定理~25.11(iv)",
    "Proposition~47.3": "命题~47.3",
    "Definition~8.14": "定义~8.14",
    "Lemma~47.2": "引理~47.2",
    "Lemma~47.1": "引理~47.1",
    "Lemma~47.4": "引理~47.4",
    "Proposition~47.3(2)": "命题~47.3(2)",
    "Theorem~48.3": "定理~48.3",
    "Lemma~48.6": "引理~48.6",
    "\\S48": "\\S48",
    "Lemmas~48.5 and~48.6": "引理~48.5 和~48.6",
    "Lemma~48.5": "引理~48.5",
    "Theorem~49.6": "定理~49.6",
    "Lemma~49.1": "引理~49.1",
    "Proposition~47.3(3)": "命题~47.3(3)",
    "Lemma~49.3": "引理~49.3",
    "Lemma~49.4": "引理~49.4",
    "Theorem~50.4": "定理~50.4",
    "Theorem~7.8": "定理~7.8",
    "Proposition~8.5": "命题~8.5",
    "Proposition~8.2": "命题~8.2",
    "Proposition~50.3": "命题~50.3",
    "Theorem~8.8": "定理~8.8",
    "Proposition~50.2": "命题~50.2",
    "Example~9.1.12": "例~9.1.12",
    "Lemmas~9.6 and~9.7": "引理~9.6 和~9.7",
    "\\S1.11": "\\S1.11",
    "Lemma~9.6": "引理~9.6",
    "Lemma~27.3": "引理~27.3",
    "Definitions~5.4 and~11.2": "定义~5.4 和~11.2",
    "Theorem~3.1, (3.2)": "定理~3.1，(3.2)",
    "Corollary~10.7": "推论~10.7",
    "Theorems~10.7 and~25.11": "定理~10.7 和~25.11",
    "Lemma~25.5": "引理~25.5",
    "Proposition~7.5": "命题~7.5",
    "Lemma~7.7": "引理~7.7",
    "Propositions~11.13 and~11.14": "命题~11.13 和~11.14",
    "Lemma~25.7": "引理~25.7",
    "Lemma~25.12": "引理~25.12",
    "Theorem~25.11(i)": "定理~25.11(i)",
    "Definitions~11.6 and~11.7": "定义~11.6 和~11.7",
    "Lemma~11.5": "引理~11.5",
    "Theorem~8.6.5": "定理~8.6.5",
    "p.~551, (3.4)": "第~551~页，(3.4)",
    "Definitions~55.2 and~55.7": "定义~55.2 和~55.7",
    "Definitions~11.5 and~11.7": "定义~11.5 和~11.7",
    "Definition~6.3(i)": "定义~6.3(i)",
    "(55.2)": "(55.2)",
    "Definition~55.5": "定义~55.5",
    "Definition~7.3": "定义~7.3",
    "Proposition~3.11": "命题~3.11",
    "\\S\\S2.1--2.2, Lemma~2.4 and \\S3.2": "\\S\\S2.1--2.2，引理~2.4 和~\\S3.2",
    "Theorem~8.10": "定理~8.10",
    "Corollary~37.6": "推论~37.6",
    "Theorem~27.8": "定理~27.8",
    "Lemma~38.6": "引理~38.6",
    "Proposition~37.4": "命题~37.4",
    "Equation~2.3": "式~2.3",
    "Lemma~14.6": "引理~14.6",
    "Proposition~14.5": "命题~14.5",
    "Lemmas~14.6 and~14.8": "引理~14.6 和~14.8",
    "Proposition~14.3": "命题~14.3",
    "Lemma~14.8": "引理~14.8",
    "Lemmas~11.19 and~6.4": "引理~11.19 和~6.4",
    "Proposition~23.15": "命题~23.15",
    "Remark~23.13": "注~23.13",
    "Lemma~17.2": "引理~17.2",
    "Corollary~51.3": "推论~51.3",
    "Theorem~52.6": "定理~52.6",
    "Corollary~52.11": "推论~52.11",
    "(3.7.2)": "(3.7.2)",
    "Theorems~3.2 and~3.8": "定理~3.2 和~3.8",
    "Theorem~3.8": "定理~3.8",
    "(3.7.1)--(3.7.2)": "(3.7.1)--(3.7.2)",
    "\\S\\S6.1.1--6.1.2": "\\S\\S6.1.1--6.1.2",
    "Proposition~53.1": "命题~53.1",
    "Theorem~9.18": "定理~9.18",
    "Theorem~53.5": "定理~53.5",
    "Definition~54.1": "定义~54.1",
    "Corollary~54.5": "推论~54.5",
    "Corollary~12.13": "推论~12.13",
    "\\S4, Theorem~4.1": "\\S4，定理~4.1",
    "Theorem~1.2.1 and \\S1.3": "定理~1.2.1 和~\\S1.3",
    "2.10 and Corollary~2.13": "2.10 和推论~2.13",
    "Lemma~4.8 and Proposition~6.1": "引理~4.8 和命题~6.1",
    "Proposition~1.5.1": "命题~1.5.1",
    "Theorem~10.7": "定理~10.7",
    "Lemma~22.2": "引理~22.2",
    "Definition~53.2": "定义~53.2",
    "Definition~53.4": "定义~53.4",
    "Definition~53.4(4)": "定义~53.4(4)",
    "Theorems~12.3 and~5.13": "定理~12.3 和~5.13",
    "Lemma~31.2": "引理~31.2",
    "Lemmas~27.3 and~27.4": "引理~27.3 和~27.4",
    "Lemma~73.3": "引理~73.3",
    "Proposition~24.2": "命题~24.2",
    "Equation~3.2": "式~3.2",
    "Definition~24.3": "定义~24.3",
    "Definition~53.4(5)": "定义~53.4(5)",
    "Proposition~24.5": "命题~24.5",
    "Proposition~9.17": "命题~9.17",
    "Proposition~5.1": "命题~5.1",
    "Definition~26.2": "定义~26.2",
    "Theorems~10.4 and~12.3": "定理~10.4 和~12.3",
    "Definition~39.1": "定义~39.1",
    "Remark~2.5": "注~2.5",
    "Theorem~1.14": "定理~1.14",
    "Theorem~4.1": "定理~4.1",
    "Proposition~4.2.5 and Theorems~4.3.1 and~4.4.4": "命题~4.2.5 和定理~4.3.1 和~4.4.4",
    "Theorem~1.10.1": "定理~1.10.1",
    "Equation~54.1": "式~54.1",
    "Lemma~54.2": "引理~54.2",
    "Definitions~55.2, 55.5 and~55.7": "定义~55.2，55.5 和~55.7",
    "Theorem~55.6": "定理~55.6",
    "Lemma~55.3(2)": "引理~55.3(2)",
    "Corollary~64.4": "推论~64.4",
    "Definition~62.6": "定义~62.6",
    "Corollary~55.13": "推论~55.13",
    "Theorem~62.19": "定理~62.19",
    "\\S1, p.~52": "\\S1，第~52~页",
    "Theorem~62.14": "定理~62.14",
    "Definition~62.12": "定义~62.12",
    "Theorem~62.16": "定理~62.16",
    "Theorem~63.4": "定理~63.4",
    "Proposition~62.17": "命题~62.17",
    "Proposition~3.6": "命题~3.6",
    "\\S1": "\\S1",
    "Lemma~2.3.1, Theorem~2.3.2 and \\S3.6": "引理~2.3.1，定理~2.3.2 和~\\S3.6",
    "(6-2)": "(6-2)",
    "Lemma~9.11": "引理~9.11",
    "Lemma~62.18": "引理~62.18",
    "(65.1)": "(65.1)",
    "Theorem~66.7": "定理~66.7",
    "Proposition~8.15": "命题~8.15",
    "Theorems~9.15 and~10.7": "定理~9.15 和~10.7",
    "\\S6.1, Theorem~5": "\\S6.1，定理~5",
    "p.~544": "第~544~页",
    "Theorem~7.13": "定理~7.13",
    "p.~157": "第~157~页",
    "Lemma~20.1": "引理~20.1",
    "Theorem~19.6": "定理~19.6",
    "(18.4)": "(18.4)",
    "Theorem~26.3": "定理~26.3",
    "Corollaries~32.5 and~32.6": "推论~32.5 和~32.6",
    "Section~\\inConstruction{subsection}{1.2}": "第~\\inConstruction{subsection}{1.2}~小节",
    "(6.2)--(6.4) and Section~7": "(6.2)--(6.4) 和第~7~节",
    "p.~95, problem~(a)": "第~95~页，问题~(a)",
    "Ch.~I, Theorem~(6.3)": "第~I~章，定理~(6.3)",
    "Ch.~1": "第~1~章",
    "v1, p.~6, (6)--(7)": "v1，第~6~页，(6)--(7)",
    "p.~212, n.~7 and \\S4.5": "第~212~页，注~7 和 \\S4.5",
    "discussion following Theorem~1.1 and \\S1.2": "定理~1.1 后的讨论和 \\S1.2",
    "Sections~\\inConstruction{section}{5} and~\\inConstruction{section}{13}": "第~\\inConstruction{section}{5}~节和第~\\inConstruction{section}{13}~节",
    "Fact~5.1.2.1 and Definition~4.2.4.1(ii)": "事实~5.1.2.1 和定义~4.2.4.1(ii)",
    "\\S2, (2.1) and Theorem~(2.2)(a),(b)": "\\S2，(2.1) 和定理~(2.2)(a),(b)",
    "Lemma~2.4 and the following paragraph": "引理~2.4 及其后一段",
    "Corollary~1.8 and corrigendum": "推论~1.8 及勘误",
    "\\S1, before (1)": "\\S1，(1) 之前",
    "(10.2.11)(c)": "(10.2.11)(c)",
    "v3, \\S1, pairing~(3)": "v3，\\S1，配对~(3)",
    "Examples~3.10.1 and~3.11": "例~3.10.1 和~3.11",
    "Expos\\'e~IX, Theorem~3.6": "第~IX~讲，定理~3.6",
    "\\S\\S4.4--4.5, p.~215 (a)": "\\S\\S4.4--4.5，第~215~页 (a)",
    "Chapter~I, Theorem~4.10 and Corollary~4.15 and Sections~2, 5": "第~I~章，定理~4.10、推论~4.15 及第~2、5~节",
    "Chapter~II, Theorem~1.1(a),(b)": "第~II~章，定理~1.1(a),(b)",
    "(22), (24) and the discussion following (24)": "(22)、(24) 及 (24) 后的讨论",
    "Exposé~IX, Proposition~3.5": "第~IX~讲，命题~3.5",
    "v3, Theorem~5.19": "v3，定理~5.19",
    "after Theorem~0.3": "定理~0.3 之后",
    "Proposition~2.8 and Theorem~6.3, over $K$": "命题~2.8 和定理~6.3，基域为 $K$",
    "annotated Proposition~9.5.3": "附注释的命题~9.5.3",
    "properties P1 and P2": "性质 P1 和 P2",
    "Proposition~5.2, Step~2": "命题~5.2，第~2~步",
    "pp.~4249--4251": "第~4249--4251~页",
    "proof of Proposition~2.8": "命题~2.8 的证明",
    "Corollary~2.22, pp.~451--452": "推论~2.22，第~451--452~页",
    "pp.~471--472, \\S1": "第~471--472~页，\\S1",
    "Expos\\'e~XVI, 1.6 and 4.1": "第~XVI~讲，1.6 和 4.1",
    "Theorem~4.2 and Corollary~4.3, with $D$ empty": "定理~4.2 和推论~4.3，取 $D$ 为空",
    "Expos\\'e~XVI, Corollary~1.6": "第~XVI~讲，推论~1.6",
    "Expos\\'e~XI, Theorem~4.4(iii)": "第~XI~讲，定理~4.4(iii)",
    "Sections~3.5--3.6": "第~3.5--3.6~节",
    "Section~3.6(a),(b)": "第~3.6~节 (a),(b)",
    "Exposé~XII, Theorem~5.1": "第~XII~讲，定理~5.1",
    "Sections~2, 13": "第~2、13~节",
    "(10.2.11)(b)--(c)": "(10.2.11)(b)--(c)",
    "v3, Corollary~6.12": "v3，推论~6.12",
    "proof of Proposition~10.15, p.~106": "命题~10.15 的证明，第~106~页",
    "v2, Theorem~5.3.10, Proposition~5.3.14, Definition~5.3.17 and Remark~6.2.3.10": "v2，定理~5.3.10、命题~5.3.14、定义~5.3.17 和注~6.2.3.10",
    "Theorem~4.9, Figure~4.9.1 and \\S7": "定理~4.9、图~4.9.1 和 \\S7",
    "end of \\S3.12": "\\S3.12 末尾",
    "Section~40": "第~40~节",
    "Lemma~3.23 in \\href{https://arxiv.org/pdf/1602.03148v3}{the preprint}": "引理~3.23，见\\href{https://arxiv.org/pdf/1602.03148v3}{预印本}",
    "pp.~144--145, Lemma~9.2.13": "第~144--145~页，引理~9.2.13",
    "Theorem~5.2 and Construction~5.5": "定理~5.2 和构造~5.5",
    "Remark~5.4 and Construction~5.5": "注~5.4 和构造~5.5",
    "Section~41": "第~41~节",
    "Section~43": "第~43~节",
    "Subsection~14.3": "第~14.3~小节",
    "Section~30": "第~30~节",
    "Expos\\'e~IX, Theorem~6.1 and Corollary~6.4": "第~IX~讲，定理~6.1 和推论~6.4",
    "Expos\\'e~XII, Theorem~5.1": "第~XII~讲，定理~5.1",
    "Chapter~VII, Corollary~1.3": "第~VII~章，推论~1.3",
    "Chapter~VII, (2.1), (3.2)": "第~VII~章，(2.1)、(3.2)",
    "Lemma~3.1, proof of (3)": "引理~3.1，(3) 的证明",
    "Subsection~45.1": "第~45.1~小节",
    "Subsection~48.1": "第~48.1~小节",
    "\\S6.1, pp.~378--379, (11)--(12)": "\\S6.1，第~378--379~页，(11)--(12)",
    "A, formula~I, pp.~39--40": "A，公式~I，第~39--40~页",
    "Subsection~43.2": "第~43.2~小节",
    "Ch.~II, \\S1, pp.~26--27": "第~II~章，\\S1，第~26--27~页",
    "pp.~1--3": "第~1--3~页",
    "Ch.~I, Proposition~2~bis, pp.~22--23": "第~I~章，命题~2~bis，第~22--23~页",
    "Section~14": "第~14~节",
    "\\S4.5, pp.~214--215": "\\S4.5，第~214--215~页",
    "Figure~3": "图~3",
    "Section~12": "第~12~节",
    "Theorem~8.1 and the ensuing discussion": "定理~8.1 及随后的讨论",
    "after (3.3)": "(3.3) 之后",
    "v2, Definition~2.1": "v2，定义~2.1",
    "Appendix~A.1": "附录~A.1",
    "Chapter~III, \\S1, Proposition~1 and Corollaries~2--3": "第~III~章，\\S1，命题~1 和推论~2--3",
    "p.~43, proof of Corollary~2": "第~43~页，推论~2 的证明",
    "Chapter~II, (2.12) and Notes": "第~II~章，(2.12) 和注记",
    "Chapter~I, Corollary~5.4": "第~I~章，推论~5.4",
    "\\S2, Theorem~(2.2)(a),(b)": "\\S2，定理~(2.2)(a),(b)",
    "Theorem~(5.1), pp.~263--264": "定理~(5.1)，第~263--264~页",
    "(2.13)(b), Proposition~(5.3)": "(2.13)(b)，命题~(5.3)",
    "Chapter~II, (2.7)--(2.8) and Notes": "第~II~章，(2.7)--(2.8) 和注记",
    "Chapter~VIII, Corollary~7.2(a)": "第~VIII~章，推论~7.2(a)",
    "Introduction, Theorem~A": "引言，定理~A",
    "pp.~543--544, main Theorem~(ii)": "第~543--544~页，主定理~(ii)",
    "Introduction, Theorem~A, (2) to (6)": "引言，定理~A，从 (2) 到 (6)",
    "Section~19.4": "第~19.4~节"
}
BODY_LINKS = {
    "\\href{https://www.ihes.fr/~maxim/TEXTS/Periods.pdf}{Kontsevich and Zagier, \\S3.5}": "\\href{https://www.ihes.fr/~maxim/TEXTS/Periods.pdf}{Kontsevich 和 Zagier，\n第~3.5~节}",
    "\\href{https://www.dpmms.cam.ac.uk/~ajs1005/preprints/remarks.pdf}{Scholl, \\S V, pp.~10--11}": "\\href{https://www.dpmms.cam.ac.uk/~ajs1005/preprints/remarks.pdf}{Scholl，\n第~V~节，第~10--11~页}",
    "\\href{https://arxiv.org/pdf/1602.03148v3}{the preprint}": "\\href{https://arxiv.org/pdf/1602.03148v3}{预印本}",
    "\\href{https://doi.org/10.4310/jdg/1214445039}{Tian's proof of Lemma~1.2}": "\\href{https://doi.org/10.4310/jdg/1214445039}{Tian 对引理~1.2 的证明}",
    "\\href{https://www.numdam.org/article/ASENS_1989_4_22_2_181_0.pdf}{(II,\nTheorem~1.3 and Remark~1.5)}": "\\href{https://www.numdam.org/article/ASENS_1989_4_22_2_181_0.pdf}{（II，\n定理~1.3 和注记~1.5）}",
    "\\href{https://doi.org/10.4064/aa103-4-5}{Rumely's proof of\nthe Fekete--Szeg\\H{o} theorem with splitting conditions,\nPart~II, pp.~361--362 and 398--399}": "\\href{https://doi.org/10.4064/aa103-4-5}{Rumely 对带分裂条件的 Fekete--Szeg\\H{o} 定理的证明，\n第二部分，第~361--362 页和第~398--399 页}",
    "\\href{https://groupoids.org.uk/pdffiles/twistedez.pdf}{R.~Brown}": "\\href{https://groupoids.org.uk/pdffiles/twistedez.pdf}{R.~Brown}",
    "\\href{https://matwbn.icm.edu.pl/ksiazki/cm/cm75/cm75110.pdf}{Krause}": "\\href{https://matwbn.icm.edu.pl/ksiazki/cm/cm75/cm75110.pdf}{Krause}",
    "\\href{https://imath.kyiv.ua/~drozd/Action.pdf}{Drozd, \\S1, p.~53}": "\\href{https://imath.kyiv.ua/~drozd/Action.pdf}{Drozd，\n第~1~节，第~53~页}",
    "\\href{https://arxiv.org/pdf/0810.2037v2}{Bekkert, Drozd and Futorny,\n\\S1}": "\\href{https://arxiv.org/pdf/0810.2037v2}{Bekkert、Drozd 和 Futorny，\n第~1~节}",
    "\\href{https://www.sciencedirect.com/science/article/pii/0022404973900261}{Adelman}": "\\href{https://www.sciencedirect.com/science/article/pii/0022404973900261}{Adelman}",
    "\\href{https://pnp.mathematik.uni-stuttgart.de/fbm/Stein/msc.pdf}{Stein}": "\\href{https://pnp.mathematik.uni-stuttgart.de/fbm/Stein/msc.pdf}{Stein}",
    "\\href{https://doi.org/10.1017/S0013091500002698}{Wright,\nLemma~1 and first proof of Theorem~1, pp.~139--140}": "\\href{https://doi.org/10.1017/S0013091500002698}{引理~1 和定理~1 的第一个证明，\n第~139--140~页}"
}


CITE = re.compile(r"\\cite\[([^]]+)\](?=\{)")
EVENT = re.compile(
    r"\\begin\{(equation\*?|align\*?|gather\*?|multline\*?|alignat\*?|tikzpicture|tabular\*?|longtable)\}.*?\\end\{\1\}"
    r"|\\\[.*?\\\]|(?<!\\)\$.*?(?<!\\)\$|\\\(.*?\\\)"
    r"|\\Crefrange\{[^{}]*\}\{[^{}]*\}|\\hyperref\[[^]]+\]"
    r"|\\(?:ref|Cref|cref|eqref|label|pageref|cite)\*?(?:\[[^]]*\])?\{[^{}]+\}"
    r"|\\(?:addtocounter|setcounter)\{[^{}]+\}\{[^{}]+\}"
    r"|\\(?:stepcounter|refstepcounter|begin|end)\{[^}]+\}"
    r"|\\(?:inArtin|inConstruction|inComparison|inElliptic|inLFunctions|ixpair|href|hypertarget)\{[^{}]*\}\{[^{}]*\}"
    r"|\\(?:ixpage|ixhead|getpagerefnumber)\{[^{}]*\}"
    r"|\\(?:ixsubterm|ixterm|ixparent|hypertarget|phantomsection|footnotemark|footnotetext)\b"
    r"|\\(?:part|section|subsection|subsubsection|paragraph|caption|tableofcontents|qed|item|footnote|filbreak|par)\b",
    re.S,
)


def translate_markers(src):
    def locator(match):
        key = " ".join(match[1].split())
        if key not in LOCATORS:
            raise ValueError(f"Unreviewed reference locator in 0760: {key}")
        return r"\cite[" + LOCATORS[key] + "]"
    src = CITE.sub(locator, src)
    for en, zh in PREDICATES.items():
        src = src.replace(CITE.sub(locator, en), zh)
    # One link occurs inside a translated citation locator.
    for en, zh in BODY_LINKS.items():
        src = src.replace(en, zh)
    return src


def event_rows(src):
    """Compare all formula tokens in order with the surrounding references and counters."""
    return [[tuple(re.findall(r"\\[A-Za-z]+|\\.|[^\s]", m[0])) for m in EVENT.finditer(block)]
            for block in re.split(r"\n\s*\n", src.strip())]


def prepare(pa, a, pb, b):
    """Check the exact source and make reviewed changes visible to the common checker."""
    statement_aliases(pb)
    for source, pinned in LINKS.items():
        if pa.count(source) != 1 or pb.count(pinned) != 1:
            raise ValueError("0760 companion link or named destination rule changed")
        pa = pa.replace(source, pinned)
    for header in pa, pb:
        for declaration in (r"\author{OpenAI}", r"\date{}", r"\renewcommand{\thepart}{\Roman{part}}", RESERVE):
            if header.count(declaration) != 1:
                raise ValueError("0760 author, date, alias or numbering changed")
    if pb.count(r"\title{综合算术上同调 III\\周期、高度与调节子}") != 1:
        raise ValueError("0760 title changed")
    for declaration in (r"\setcounter{tocdepth}{1}", r"\setcounter{secnumdepth}{3}",
                        r"\DeclareFontFamily{U}{rsfs}{\skewchar\font127}",
                        r"\DeclareFontShape{U}{rsfs}{m}{n}{<-6.5>rsfs5<6.5-8>rsfs7<8->rsfs10}{}",
                        r"\DeclareMathAlphabet{\mathscr}{U}{rsfs}{m}{n}"):
        if pb.count(declaration) != 1:
            raise ValueError("0760 math alphabet, contents or numbering changed")
    # ctexart places the field macros before the definition style.
    fields = "\n".join(r"\newcommand{\%s}{\mathbf %s}" % (c, c) for c in "RQZC")
    eq = r"\numberwithin{equation}{section}"
    style = r"\theoremstyle{definition}"
    if any(src.count(value) != 1 for src in (pa, pb) for value in (fields, eq, style)):
        raise ValueError("0760 field or equation declaration changed")
    pb = pb.replace(fields, "").replace(RESERVE, RESERVE + "\n" + fields)
    for name in ("claim", "convention", "construction", "notation", "assumption"):
        unused = r"\newtheorem{" + name + "}[theorem]{" + name.title() + "}"
        if pa.count(unused) != 1 or any(r"\begin{" + name + "}" in body for body in (a, b)):
            raise ValueError("0760 unexpected statement environment: " + name)
        pa = pa.replace(unused, "")
    alias = r"\newcommand{\zhrefname}[2]{\crefname{#1}{#2}{#2}\Crefname{#1}{#2}{#2}}"
    if pb.count(alias) != 1:
        raise ValueError("0760 Chinese cross-reference format changed")
    pb = pb.replace(alias, "")
    if a.count(WRAPPER) != 1 or b.count(r"\maketitle") != 1:
        raise ValueError("0760 title wrapper changed")
    a = a.replace(WRAPPER + "\n", "").replace(
        "\\pdfbookmark[0]{Title and abstract}{cover}\n",
        "\\pdfbookmark[1]{题名与摘要}{cover}\n\\maketitle\n")
    if not all(b.count(x) == 1 for x in (r"\pdfbookmark[1]{目录}{contentsmark}",
                                          r"\pdfbookmark[1]{题名与摘要}{cover}",
                                          r"\section{引言}\label{intro}")):
        raise ValueError("0760 front matter changed")
    for en, zh in (("Companion papers", "配套论文"), ("Other references", "其他参考文献")):
        if b.count(r"\textit{" + zh + "}") != 1:
            raise ValueError("0760 bibliography heading changed")
        a = a.replace(r"\textit{" + en + "}", r"\textit{" + zh + "}")
    begin = r"\begin{thebibliography}"
    running = "\\markboth{术语索引}{术语索引}\n"
    guard = "\\par}\n\\nopagebreak[4]\n译名《"
    if b.count(running) != 1 or b.count(guard) != 10:
        raise ValueError("0760 index header or bibliography page break changed")
    b = b.replace(running, "").replace(guard, "\\par}\n译名《")
    index = r"\label{index:terms}"
    for marker, title, prefix in ((index, "术语索引", False), (begin, "参考文献", True)):
        command = r"\addcontentsline{toc}{section}{" + title + "}"
        pair = command + "\n" + marker if prefix else marker + "\n" + command
        if b.count(pair) != 1 or b.count(command) != 1:
            raise ValueError("0760 contents target missing: " + title)
        b = b.replace(pair, ("\n" if prefix else "") + marker)
    a = translate_markers(a)
    figures = figure_tokens(a)
    if len(figures) != 15 or figures != figure_tokens(b):
        raise ValueError("0760 TikZ token mismatch")
    left, right = (s.split(begin, 1)[0] for s in (a, b))
    check_index(left, right)
    index_titles(right)
    for label, kind, count in (("locator:IV:5.1", "小节", 1), ("locator:IV:1.1", "小节", 1),
                               ("lift:disk", "节", 2), ("ar:finite", "节", 1)):
        ref = r"\ref{" + label + "}"
        if left.count(r"\S" + ref) != 1 or right.count("第~" + ref + "~" + kind) != count:
            raise ValueError("0760 section sign or target changed: " + label)
    for link in BODY_LINKS.values():
        if left.count(link) != 1 or right.count(link) != 1:
            raise ValueError("0760 translated link or locator changed")
    ea, eb = map(event_rows, (left, right))
    if ea != eb:
        i = next((i for i, (x, y) in enumerate(zip(ea, eb), 1) if x != y),
                 min(len(ea), len(eb)) + 1)
        raise ValueError(f"0760 event mismatch in paragraph {i}")
    page = r"\newcommand{\ixpage}[1]{\hyperref[#1]{\pageref*{#1}}}"
    for source in (left, right):
        if source.count(page) != 1:
            raise ValueError("0760 index link macro changed")
        index_targets(source)
    a, b = (s.replace(page, r"\newcommand{\ixpage}[1]{}") for s in (a, b))
    b = verify_titles(a, b)
    return pa, a, pb, b


def index_titles(src):
    """Check headwords even when several terms are printed on one source line."""
    if src.count(r"\ixhead{A}") != 1:
        raise ValueError("0760 missing index start")
    body = src.split(r"\ixhead{A}")[1].split(r"\end{multicols}")[0]
    groups = re.split(r"(?=\\ix(?:parent|term|subterm|head)\{)", body)[1:]
    kinds = [g.split("{", 1)[0] for g in groups]
    counts = [kinds.count(tag) for tag in (r"\ixparent", r"\ixterm", r"\ixsubterm", r"\ixhead")]
    entries = [g.split("{", 1)[1].split(r"}{\ix", 1)[0].rstrip().removesuffix("}")
               for g in groups if not g.startswith(r"\ixhead")]
    names = [v for v in entries if not re.search(r"[\u4e00-\u9fff]", v)]
    if counts != [45, 129, 201, 22] or names != [
            "Betti", "de Rham", "Frobenius", r"$J_P(Y)$", "Lie", "Selmer", "Tate"]:
        raise ValueError("0760 missing Chinese index title")


def index_targets(src):
    index = src.split(r"\begin{multicols}")[-1].split(r"\end{multicols}")[0]
    labels = set(re.findall(r"\\label\{([^}]+)\}", src))
    pages = re.findall(r"\\ixpage\{([^}]+)\}", index)
    pairs = re.findall(r"\\ixpair\{([^}]+)\}\{([^}]+)\}", index)
    targets = set(pages) | {k for pair in pairs for k in pair}
    if len(pages) != 229 or len(pairs) != 103 or not targets <= labels:
        raise ValueError("0760 missing index page, pair or referenced label")
    return targets


def verify_titles(a, b):
    """Keep original bibliography and check both titles in compound entries."""
    pattern = r"(?m)^\\bibitem(?:\[[^]]*\])?\{([^}]+)\}"
    def refs(src):
        return re.split(pattern, src.split(r"\begin{thebibliography}")[1])[1:]
    en, zh = refs(a), refs(b)
    if len(en) != 266 or en[::2] != zh[::2]:
        raise ValueError("0760 bibliography keys changed")
    line = re.compile(r"(?m)^译名《([^》\n]+)》。(?:(载于|另见)《([^》\n]+)》)?([^\n]*)$")
    def math(src):
        return [re.findall(r"\\[A-Za-z]+|\\.|[^\s]", m[0])
                for m in re.finditer(r"(?<!\\)\$.*?(?<!\\)\$|\\\(.*?\\\)", src, re.S)]
    for key, x, y in zip(en[::2], en[1::2], zh[1::2]):
        found = line.findall(y)
        if len(found) != 1 or line.sub("", y).split() != x.split():
            raise ValueError("0760 original bibliography altered: " + key)
        title, conjunction, work, note = found[0]
        books = ("BK", "DeligneValues", "FontainePR", "KolStructure", "MazurTateHeight",
                 "pathsHain", "ivScholl", "ivTateDiv", "ivAuslander", "ivFreydReflection")
        kind = "载于" if key in books else ""
        if (kind != conjunction or not re.search(r"[\u4e00-\u9fff]", title)
                or (kind and not re.search(r"[\u4e00-\u9fff]", work))
                or math(title + " " + work + " " + note) != math(x)
                or re.search(r"\\(?:input|include|cite|label|ref|url|href)\b", note)):
            raise ValueError("0760 Chinese title or title math changed: " + key)
    # The shared checker expects just the first title on its own line.
    return line.sub(lambda m: "译名《" + m[1] + "》。", b)
