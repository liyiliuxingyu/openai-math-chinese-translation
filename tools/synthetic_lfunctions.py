"""Structural checks for the 25 December edition of paper 0762."""
import re

from artin_interpolation import WRAPPER
from bsd_equivariant import check_index, figure_tokens, statement_aliases

LINKS = {
    "\\newcommand{\\inConstruction}[2]{\\href{../Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/paper.pdf\\##1.#2}{#2}}": "\\newcommand{\\inConstruction}[2]{\\href{https://raw.githubusercontent.com/openai/math/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/paper.pdf\\#nameddest=#1.#2}{#2}}",
    "\\newcommand{\\inComparison}[2]{\\href{../Synthetic-arithmetic-cohomology-II-Comparison-to-Galois-cohomology-December-25-2026/paper.pdf\\##1.#2}{#2}}": "\\newcommand{\\inComparison}[2]{\\href{https://raw.githubusercontent.com/openai/math/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-II-Comparison-to-Galois-cohomology-December-25-2026/paper.pdf\\#nameddest=#1.#2}{#2}}",
    "\\newcommand{\\inPeriods}[2]{\\href{../Synthetic-arithmetic-cohomology-III-Periods-heights-and-regulators-December-25-2026/paper.pdf\\##1.#2}{#2}}": "\\newcommand{\\inPeriods}[2]{\\href{https://raw.githubusercontent.com/openai/math/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-III-Periods-heights-and-regulators-December-25-2026/paper.pdf\\#nameddest=#1.#2}{#2}}",
    "\\newcommand{\\inElliptic}[2]{\\href{../The-strong-Birch-and-Swinnerton-Dyer-conjecture-for-elliptic-curves-over-Q-December-25-2026/paper.pdf\\##1.#2}{#2}}": "\\newcommand{\\inElliptic}[2]{\\href{https://raw.githubusercontent.com/openai/math/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-strong-Birch-and-Swinnerton-Dyer-conjecture-for-elliptic-curves-over-Q-December-25-2026/paper.pdf\\#nameddest=#1.#2}{#2}}",
    "\\newcommand{\\inBSD}[2]{\\href{../The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/paper.pdf\\##1.#2}{#2}}": "\\newcommand{\\inBSD}[2]{\\href{https://raw.githubusercontent.com/openai/math/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/paper.pdf\\#nameddest=#1.#2}{#2}}"
}

RESERVE = "\\newcommand{\\reservehead}[1]{\n  \\AtBeginEnvironment{#1}{\\crefalias{theorem}{#1}}\n  \\BeforeBeginEnvironment{#1}{\\ReserveHeading{3.5\\baselineskip}}}"
PREDICATES = {
    "\\text{degree }": "\\text{次数 }",
    "\\text{harmonic near zero}": "\\text{在零点附近调和}",
    "\\text{holomorphic}": "\\text{全纯}",
    "\\text{for every orbit $\\mathcal O$.}": "\\text{对每条轨道 $\\mathcal O$ 都成立。}",
    "\\text{with}": "\\text{与}",
    "\\text{is transcendental.}": "\\text{是超越数。}",
    "M\\text{ on }I": "M\\text{ 定义在 }I\\text{ 上}",
    "\\text{in }L^1_{\\rm loc}(\\C).": "\\text{在 }L^1_{\\rm loc}(\\C)\\text{ 中成立。}",
    "\\text{switch}": "\\text{切换}",
    "\\text{in degrees one and two}.": "\\text{位于一次和二次。}",
    "\\quad\\text{on }V.": "\\quad\\text{在 }V\\text{ 上成立。}",
    "\\text{at infinity}": "\\text{在无穷素位处}",
    "\\quad\\text{over }p,": "\\quad\\text{在 }p\\text{ 上方},",
    "\\text{global column}": "\\text{整体列}",
    "\\text{integral column}": "\\text{整列}",
    "\\text{if }\\log Q\\ge 2P(t).": "\\text{当 }\\log Q\\ge 2P(t)\\text{ 时。}",
    "\\text{log radius }": "\\text{对数半径为 }",
    "\\text{at cost }": "\\text{代价为 }",
    "\\quad\\text{on }L_s": "\\quad\\text{作用于 }L_s",
    "\\quad\\text{on }L_l": "\\quad\\text{作用于 }L_l",
    "\\mathrm{outward}": "\\text{向外}",
    "\\mathrm{return}": "\\text{返回}",
    "\\text{where }E_i(t,g)>0 .": "\\text{当 }E_i(t,g)>0\\text{ 时。}",
    "{Rank estimate\\\\$R=n/B_0$}": "{秩估计\\\\$R=n/B_0$}",
    "{Log radius estimate\\\\$R=T$}": "{对数半径估计\\\\$R=T$}",
    "\\prod_{j\\ {\\rm active}}": "\\prod_{j\\ \\text{活跃}}",
    "\\prod_{i\\ {\\rm spectator}}": "\\prod_{i\\ \\text{为附加因子}}",
    "\\prod_{j\\ {\\rm spectator}}": "\\prod_{j\\ \\text{为附加因子}}",
    "\\prod_{j\\ {\\rm active\\ leaf}}": "\\prod_{j\\ \\text{为活跃叶}}",
    "\\text{for reading}": "\\text{用于读取}",
    "\\text{for reassembly}": "\\text{用于重新组装}",
    "\\text{support}": "\\text{支集}",
    "\\text{thickness}": "\\text{厚度}",
    "\\text{ uses }": "\\text{ 使用 }",
    "\\text{center }": "\\text{中心 }",
    "\\text{at final removal}": "\\text{在最终移除时}",
    "\\text{at insertion of $*$ as root}": "\\text{在将 $*$ 作为根插入时}",
    "\\mathrm{root}=s": "\\text{根}=s",
    "\\text{scalar}": "\\text{标量}",
    "\\text{with coefficients}": "\\text{带系数}",
    "\\text{in degree }": "\\text{在次数 }",
    "\\text{in }\\mathsf Q": "\\text{在 }\\mathsf Q\\text{ 中}",
    "\\text{for }M=V": "\\text{若 }M=V",
    "\\text{for every }v .": "\\text{对每个 }v\\text{ 都成立。}",
    "\\text{over } A'_P\\otimes\\Q .": "\\text{在 } A'_P\\otimes\\Q\\text{ 上。}",
    "\\text{over }\\Q .": "\\text{在 }\\Q\\text{ 上。}",
    "\\text{at every }v ,": "\\text{在每个 }v\\text{ 处均成立，}",
    "\\text{divisor}": "\\text{除子}",
    "\\text{point for the division label}": "\\text{给出等分标号的点}",
    "\\text{initial }": "\\text{起始表 }",
    "\\text{final}": "\\text{终止表}",
    "\\text{bridge}": "\\text{桥接表}",
    "\\text{none}": "\\text{无}",
    "\\text{for every eligible pair}": "\\text{对每个符合条件的点对}",
    "\\text{in a common patch}": "\\text{在同一块内}",
    "\\text{ has negligible image length modulo }m,": "\\text{ 模 }m\\text{ 的像长可忽略，}",
    "\\text{in the class}": "\\text{属于该类}",
    "Probe pivot": "探针主元",
    "Target pivot": "目标主元",
    "Quantity bounded": "所估计的量",
    "Point count & Cohomology length": "点数 & 上同调长度",
    "Output rank through depth $O(R)$": "深度不超过 $O(R)$ 的输出秩",
    "Cost per unit of rank": "每单位秩的代价",
    "\\text{if } x+\\phi(t)\\in D_R .": "\\text{当 }x+\\phi(t)\\in D_R\\text{ 时。}",
    "\\text{arbitrary locations}": "\\text{允许任意误差的位置}",
    "\\text{bounded-Lipschitz error}": "\\text{有界 Lipschitz 误差}",
    "\\text{cutoff}": "\\text{截断值}",
    "\\text{ integral}": "\\text{ 且为整数}",
    "\\text{sample average}": "\\text{样本平均值}",
    "\\text{or}": "\\text{或}",
    "\\text{subsum}": "\\text{子和}"
}

LOCATORS = {
    "Theorem~\\inBSD{theorem}{1.1}": "定理~\\inBSD{theorem}{1.1}",
    "pp.~79--82": "第~79--82~页",
    "Section~1, Conjectures~(A) and (B)": "第~1~节，猜想~(A) 和~(B)",
    "Corollary~3.2.4": "推论~3.2.4",
    "p.~95": "第~95~页",
    "p.~420": "第~420~页",
    "Theorem~1.1": "定理~1.1",
    "Theorem~\\inPeriods{theorem}{1.1}": "定理~\\inPeriods{theorem}{1.1}",
    "Definition~\\inElliptic{theorem}{1.3}": "定义~\\inElliptic{theorem}{1.3}",
    "\\S\\inPeriods{subsection}{92.1}": "\\S\\inPeriods{subsection}{92.1}",
    "Theorem~\\inPeriods{theorem}{92.2}": "定理~\\inPeriods{theorem}{92.2}",
    "Theorem~\\inBSD{theorem}{1.2}": "定理~\\inBSD{theorem}{1.2}",
    "Section~\\inConstruction{subsection}{1.2}": "第~\\inConstruction{subsection}{1.2}~小节",
    "Definitions~\\inConstruction{theorem}{11.10} and~\\inConstruction{theorem}{11.11}": "定义~\\inConstruction{theorem}{11.10} 和~\\inConstruction{theorem}{11.11}",
    "Definition~\\inComparison{theorem}{58.8}": "定义~\\inComparison{theorem}{58.8}",
    "Definitions~\\inElliptic{theorem}{1.2} and~\\inElliptic{theorem}{1.5}": "定义~\\inElliptic{theorem}{1.2} 和~\\inElliptic{theorem}{1.5}",
    "Proposition~\\inPeriods{theorem}{87.1}": "命题~\\inPeriods{theorem}{87.1}",
    "Theorem~\\inElliptic{theorem}{1.7}": "定理~\\inElliptic{theorem}{1.7}",
    "v4, Theorem~6.1, p.~39": "v4，定理~6.1，第~39~页",
    "Proposition~\\inPeriods{theorem}{87.1} and Theorem~\\inPeriods{theorem}{92.2}": "命题~\\inPeriods{theorem}{87.1} 和定理~\\inPeriods{theorem}{92.2}",
    "(1.1)--(1.3)": "(1.1)--(1.3)",
    "Theorem~\\inElliptic{theorem}{1.4}": "定理~\\inElliptic{theorem}{1.4}",
    "Proposition~\\inPeriods{theorem}{90.1}": "命题~\\inPeriods{theorem}{90.1}",
    "Theorem~\\inPeriods{theorem}{29.2}(3)": "定理~\\inPeriods{theorem}{29.2}(3)",
    "Theorem~\\inComparison{theorem}{9.15}(iii)": "定理~\\inComparison{theorem}{9.15}(iii)",
    "Proposition~\\inPeriods{theorem}{3.1}": "命题~\\inPeriods{theorem}{3.1}",
    "Theorem~\\inElliptic{theorem}{1.1}": "定理~\\inElliptic{theorem}{1.1}",
    "Theorem~4.1 and Equation~(14)": "定理~4.1 和式~(14)",
    "Theorem~(1.17)": "定理~(1.17)",
    "Conjecture~2.8, p.~323": "猜想~2.8，第~323~页",
    "Conjecture~5.15": "猜想~5.15",
    "Conjecture~4 and Remark~9": "猜想~4 和注~9",
    "v1, Section~2": "v1，第~2~节",
    "\\S4, p.~181": "\\S4，第~181~页",
    "\\S5, p.~184": "\\S5，第~184~页",
    "Theorem~5.17": "定理~5.17",
    "Corollary~8.3": "推论~8.3",
    "Theorem~1.2": "定理~1.2",
    "Theorem~1.3": "定理~1.3",
    "Section~\\inBSD{subsection}{1.2}": "第~\\inBSD{subsection}{1.2}~小节",
    "Section~\\inPeriods{subsection}{92.1}": "第~\\inPeriods{subsection}{92.1}~小节",
    "Section~\\inElliptic{subsection}{18.5}": "第~\\inElliptic{subsection}{18.5}~小节",
    "Lemma~\\inElliptic{theorem}{20.1}": "引理~\\inElliptic{theorem}{20.1}",
    "Corollary~\\inElliptic{theorem}{20.2}": "推论~\\inElliptic{theorem}{20.2}",
    "(\\inPeriods{equation}{90.1})": "(\\inPeriods{equation}{90.1})",
    "(\\inPeriods{equation}{92.4})": "(\\inPeriods{equation}{92.4})",
    "p.~422": "第~422~页",
    "Theorem~1": "定理~1",
    "Proposition~3 and the following remark": "命题~3 及随后的注",
    "Section~1(d)": "第~1(d)~节",
    "proof of Proposition~2": "命题~2 的证明",
    "Theorem~2": "定理~2",
    "Propositions~4 and~5": "命题~4 和~5",
    "Section~1(a) and proof of Theorem~1": "第~1(a)~节和定理~1 的证明",
    "\\S1, pp.~417--419, Conjecture~(B)": "\\S1，第~417--419~页，猜想~(B)",
    "Section~\\inPeriods{subsection}{5.1}": "第~\\inPeriods{subsection}{5.1}~小节",
    "Chapter~I, Section~10": "第~I~章，第~10~节",
    "\\S1.6(d)": "\\S1.6(d)",
    "Proposition~A.3 and Lemma~A.4": "命题~A.3 和引理~A.4",
    "Proposition~A.5": "命题~A.5",
    "Theorem~A.6": "定理~A.6",
    "Section~\\inBSD{subsection}{1.1} and Proposition~\\inBSD{theorem}{1.4}": "第~\\inBSD{subsection}{1.1}~小节和命题~\\inBSD{theorem}{1.4}",
    "Theorem~1.4": "定理~1.4",
    "Theorem~1, pp.~611--612": "定理~1，第~611--612~页",
    "Theorem~13.5(2)": "定理~13.5(2)",
    "\\S4": "\\S4",
    "Corollary~4.2": "推论~4.2",
    "Theorems~1.1(i) and~1.2(i)": "定理~1.1(i) 和~1.2(i)",
    "Corollary~8": "推论~8",
    "X.1.1(d) and Proposition~X.1.4": "X.1.1(d) 和命题~X.1.4",
    "Chapter~VI, \\S6, p.~399, sequence preceding (6.8) and Proposition~(6.8)": "第~VI~章，\\S6，第~399~页，(6.8) 之前的序列及命题~(6.8)",
    "Section~7, step~4, p.~48": "第~7~节，第~4~步，第~48~页",
    "Theorem~A-0": "定理~A-0",
    "Theorem~7.10": "定理~7.10",
    "Theorem~7.8": "定理~7.8",
    "Theorem~7.13": "定理~7.13",
    "Definition~7.12": "定义~7.12",
    "Theorem~5.1": "定理~5.1",
    "Section~7.1": "第~7.1~节",
    "Definition~1.2": "定义~1.2",
    "Section~5.1": "第~5.1~节",
    "(5.1)": "(5.1)",
    "Chapter~II, Theorem~1.1": "第~II~章，定理~1.1",
    "Theorem~1.1(i)": "定理~1.1(i)",
    "(5.2)": "(5.2)",
    "Theorem~26.5": "定理~26.5",
    "Proposition~87.1": "命题~87.1",
    "Section~6.3": "第~6.3~节",
    "Section~50.1": "第~50.1~节",
    "Section~42.1": "第~42.1~节",
    "Section~78.1": "第~78.1~节",
    "Theorem~40.5": "定理~40.5",
    "Section~66.2": "第~66.2~节",
    "Definitions~60.1 and~60.2": "定义~60.1 和~60.2",
    "Sections~60.2 and~66.2": "第~60.2~节和第~66.2~节",
    "Theorem~35.6": "定理~35.6",
    "Theorems~46.3 and~78.6": "定理~46.3 和~78.6",
    "Section~86.3": "第~86.3~节",
    "Definition~58.8": "定义~58.8",
    "Proposition~58.9": "命题~58.9",
    "Theorem~65.2": "定理~65.2",
    "Proposition~86.4": "命题~86.4",
    "Theorem~15.6": "定理~15.6",
    "Section~28": "第~28~节",
    "Corollary~55.13": "推论~55.13",
    "Theorem~66.5": "定理~66.5",
    "Theorem~78.4": "定理~78.4",
    "Theorem~67.1": "定理~67.1",
    "Theorem~2.1 and the paragraph following it": "定理~2.1 及紧接其后的一段",
    "\\S4, p.~181 and \\S5, p.~184": "\\S4，第~181~页和\\S5，第~184~页",
    "Section~60": "第~60~节",
    "Lemma~66.4": "引理~66.4",
    "Section~46": "第~46~节",
    "Theorem~46.3": "定理~46.3",
    "Theorem~34.5": "定理~34.5",
    "Section~11.1": "第~11.1~节",
    "Definition~11.3": "定义~11.3",
    "Theorems~11.8 and~24.2": "定理~11.8 和~24.2",
    "Theorems~34.3 and~50.2": "定理~34.3 和~50.2",
    "Lemma~50.1": "引理~50.1",
    "Theorem~50.2": "定理~50.2",
    "(50.1)": "(50.1)",
    "Corollary~8.13": "推论~8.13",
    "(48.2)": "(48.2)",
    "Theorem~47.4": "定理~47.4",
    "Theorem~78.6": "定理~78.6",
    "Corollary~76.3": "推论~76.3",
    "Lemma~78.2": "引理~78.2",
    "Theorems~47.4 and~78.6": "定理~47.4 和~78.6",
    "Theorems~35.6 and~46.3": "定理~35.6 和~46.3",
    "Theorem~34.3": "定理~34.3",
    "Lemma~46.2": "引理~46.2",
    "(66.1)": "(66.1)",
    "Lemma~55.3": "引理~55.3",
    "Lemma~25.7": "引理~25.7",
    "Theorem~11.23": "定理~11.23",
    "Lemma~11.19": "引理~11.19",
    "Proposition~11.17": "命题~11.17",
    "Proposition~11.18": "命题~11.18",
    "Theorem~24.2": "定理~24.2",
    "Theorem~11.8": "定理~11.8",
    "Theorem~24.3": "定理~24.3",
    "Proposition~33.1": "命题~33.1",
    "Section~57.2": "第~57.2~节",
    "Theorem~39.2": "定理~39.2",
    "Theorems~11.15 and~24.2(4)": "定理~11.15 和~24.2(4)",
    "Theorem~11.7": "定理~11.7",
    "Lemma~57.6": "引理~57.6",
    "Proposition~59.4": "命题~59.4",
    "Definition~11.4": "定义~11.4",
    "Lemma~43.5": "引理~43.5",
    "Theorem~9.4": "定理~9.4",
    "Proposition~11.13": "命题~11.13",
    "Theorem~38.5": "定理~38.5",
    "Theorem~11.15": "定理~11.15",
    "Section~59.1": "第~59.1~节",
    "Theorem~10.3": "定理~10.3",
    "Theorem~42.5": "定理~42.5",
    "Theorem~24.2(4)": "定理~24.2(4)",
    "Lemma~58.9": "引理~58.9",
    "Theorems~47.4 and~50.2": "定理~47.4 和~50.2",
    "Lemma~47.2": "引理~47.2",
    "Lemma~33.10": "引理~33.10",
    "Definition~6.3": "定义~6.3",
    "Lemma~6.4": "引理~6.4",
    "Theorems~24.2, 24.3 and~50.2": "定理~24.2、24.3 和~50.2",
    "Lemma~4.4": "引理~4.4",
    "Lemmas~66.1 and~66.4": "引理~66.1 和~66.4",
    "Lemmas~56.1 and~56.3": "引理~56.1 和~56.3",
    "(78.1)": "(78.1)",
    "Lemma~56.1": "引理~56.1",
    "(78.2)": "(78.2)",
    "Proposition~63.10": "命题~63.10",
    "Section~60.1": "第~60.1~节",
    "Section~60.2": "第~60.2~节",
    "Lemma~66.1": "引理~66.1",
    "Lemma~60.4": "引理~60.4",
    "Theorem~60.11": "定理~60.11",
    "Theorem~12.3": "定理~12.3",
    "Proposition~4.6": "命题~4.6",
    "Proposition~9.2": "命题~9.2",
    "Proposition~8.2": "命题~8.2",
    "Proposition~4.8": "命题~4.8",
    "Chapter~I, Theorem~7.3": "第~I~章，定理~7.3",
    "Section~7": "第~7~节",
    "Section~55": "第~55~节",
    "Section~55.1": "第~55.1~节",
    "Theorem~9.15": "定理~9.15",
    "Definition~9.4": "定义~9.4",
    "Definition~8.3": "定义~8.3",
    "Definition~8.14": "定义~8.14",
    "Definitions~9.2 and~9.3": "定义~9.2 和~9.3",
    "Propositions~4.6 and~4.10": "命题~4.6 和~4.10",
    "Lemma~8.4": "引理~8.4",
    "Lemma~9.6": "引理~9.6",
    "Lemma~9.7": "引理~9.7",
    "Theorem~10.7": "定理~10.7",
    "Sections~10 and~11": "第~10~节和第~11~节",
    "Theorems~10.4 and~12.3": "定理~10.4 和~12.3",
    "(9.2)": "(9.2)",
    "Lemma~10.6": "引理~10.6",
    "Corollary~10.7": "推论~10.7",
    "Lemma~10.8": "引理~10.8",
    "Theorem~10.4": "定理~10.4",
    "Lemmas~12.2 and~12.5": "引理~12.2 和~12.5",
    "Lemma~12.6": "引理~12.6",
    "Lemmas~12.8 and~12.9": "引理~12.8 和~12.9",
    "Proposition~12.10": "命题~12.10",
    "Lemma~12.12": "引理~12.12",
    "Sections~14 and~15": "第~14~节和第~15~节",
    "Section~14.1": "第~14.1~节",
    "Theorem~53.1": "定理~53.1",
    "Corollary~54.13": "推论~54.13",
    "Section~15.1": "第~15.1~节",
    "Proposition~30.10": "命题~30.10",
    "Lemma~15.2": "引理~15.2",
    "Lemma~45.3": "引理~45.3",
    "Section~18": "第~18~节",
    "Lemma~29.1": "引理~29.1",
    "Proposition~15.7": "命题~15.7",
    "Section~14.2": "第~14.2~节",
    "Lemma~15.6": "引理~15.6",
    "Proposition~26.1": "命题~26.1",
    "Proposition~54.12": "命题~54.12",
    "Theorem~1 of the arXiv version": "arXiv 版本的定理~1",
    "Théorème principal, p.~118": "主定理，第~118~页",
    "\\S4.2, (30)": "\\S4.2，(30)",
    "\\S2, (2.1), Theorem~2.1 and Lemma~2.2": "\\S2，(2.1)，定理~2.1 和引理~2.2",
    "Lemma~30.8": "引理~30.8",
    "Section~14": "第~14~节",
    "Definition~17.1": "定义~17.1",
    "Section~7.2": "第~7.2~节",
    "Lemma~9.13": "引理~9.13",
    "Expos\\'e~XII, Theorem~5.1": "第~XII~讲，定理~5.1",
    "Lemma~8.1": "引理~8.1",
    "Subsection~14.2": "第~14.2~小节",
    "Tag 0FD9": "标签 0FD9",
    "Chapter~III, Corollary~10.9 and Remark~10.9.2": "第~III~章，推论~10.9 和注~10.9.2",
    "Chapter~III, Theorem~12.11": "第~III~章，定理~12.11",
    "Theorem~5.2(b)": "定理~5.2(b)",
    "Lemma~15.8": "引理~15.8",
    "Lemma~15.2(2)": "引理~15.2(2)",
    "Proposition~8.5": "命题~8.5",
    "Propositions~2.4 and~3.11": "命题~2.4 和~3.11",
    "Section~19": "第~19~节",
    "Definitions~7.9 and~7.12": "定义~7.9 和~7.12",
    "Theorem~19.2": "定理~19.2",
    "Proposition~7.3": "命题~7.3",
    "Theorems~9.4 and~11.7": "定理~9.4 和~11.7",
    "Section~11": "第~11~节",
    "Definition~7.12(4)": "定义~7.12(4)",
    "Section~24": "第~24~节",
    "Section~9": "第~9~节",
    "Theorem~24.2(3)": "定理~24.2(3)",
    "Theorem~20.1": "定理~20.1",
    "Proposition~47.3": "命题~47.3",
    "Proposition~18.2": "命题~18.2",
    "Proposition~31.4": "命题~31.4",
    "Section~31": "第~31~节",
    "Lemma~49.1": "引理~49.1",
    "Theorem~19.3": "定理~19.3",
    "Lemma~18.3": "引理~18.3",
    "Lemma~49.3": "引理~49.3",
    "Lemma~49.4": "引理~49.4",
    "Definition~55.2": "定义~55.2",
    "Theorem~21.3": "定理~21.3",
    "Definition~21.1": "定义~21.1",
    "Theorem~25.11": "定理~25.11",
    "Lemma~4.3": "引理~4.3",
    "Section~21.2": "第~21.2~节",
    "\\S1.11": "\\S1.11",
    "Chapter~III, \\S1, Lemma~2 and Proposition~1": "第~III~章，\\S1，引理~2 和命题~1",
    "Lemma~21.7": "引理~21.7",
    "Section~22.4": "第~22.4~节",
    "Lemma~22.1": "引理~22.1",
    "Section~21.1": "第~21.1~节",
    "Section~22.2": "第~22.2~节",
    "Lemma~22.2": "引理~22.2",
    "Lemma~21.6": "引理~21.6",
    "Section~24.3": "第~24.3~节",
    "Lemma~11.21": "引理~11.21",
    "Sections~24.4 and~24.5": "第~24.4~节和第~24.5~节",
    "Lemma~23.1": "引理~23.1",
    "Section~24.1": "第~24.1~节",
    "Chapter~I, Proposition~10.20 and Chapter~II, Theorem~1.1": "第~I~章，命题~10.20 和第~II~章，定理~1.1",
    "(8), p.~362": "(8)，第~362~页",
    "Theorem~58.4": "定理~58.4",
    "Section~2": "第~2~节",
    "Theorem~45.5": "定理~45.5",
    "Theorem~59.1": "定理~59.1",
    "Proposition~33.8": "命题~33.8",
    "Section~38": "第~38~节",
    "Definitions~55.2 and~55.5": "定义~55.2 和~55.5",
    "Definition~55.5": "定义~55.5",
    "Theorems~34.3 and~34.5": "定理~34.3 和~34.5",
    "Theorem~24.2(1)": "定理~24.2(1)",
    "Theorems~32.7, 34.3 and~34.5": "定理~32.7、34.3 和~34.5",
    "Lemma~32.3": "引理~32.3",
    "Theorems~11.8 and~24.2(4)": "定理~11.8 和~24.2(4)",
    "Theorem~33.9": "定理~33.9",
    "Theorem~32.7": "定理~32.7",
    "Definition~7.9": "定义~7.9",
    "Lemma~32.6": "引理~32.6",
    "(32.1)": "(32.1)",
    "(32.2)": "(32.2)",
    "Definition~11.7": "定义~11.7",
    "Lemma~32.4": "引理~32.4",
    "Proposition~34.4": "命题~34.4",
    "Lemma~2.7": "引理~2.7",
    "Theorem~2.10": "定理~2.10",
    "Theorems~40.5 and~47.4": "定理~40.5 和~47.4",
    "Section~36": "第~36~节",
    "Proposition~36.6": "命题~36.6",
    "(47.1)": "(47.1)",
    "Theorem~38.3": "定理~38.3",
    "Theorem~55.6": "定理~55.6",
    "Theorem~39.3": "定理~39.3",
    "Corollary~47.5": "推论~47.5",
    "Lemma~76.1": "引理~76.1",
    "Lemma~75.3": "引理~75.3",
    "Theorem~76.2": "定理~76.2",
    "Lemma~56.3": "引理~56.3",
    "Theorem~4.1.2": "定理~4.1.2",
    "p.~1": "第~1~页",
    "Theorems~34.5 and~50.2": "定理~34.5 和~50.2",
    "Section~35": "第~35~节",
    "Lemma~55.3(3)": "引理~55.3(3)",
    "Lemma~2 and the preceding paragraph": "引理~2 及紧接其前的一段",
    "Section~2, proof of Theorem~1, especially (6)": "第~2~节，定理~1 的证明，特别是~(6)",
    "p.~2": "第~2~页",
    "Definition~9.2": "定义~9.2",
    "Definition~3.14": "定义~3.14",
    "Lemma~3.15": "引理~3.15",
    "Proposition~3.9": "命题~3.9",
    "Lemma~3.12": "引理~3.12",
    "Theorem~54.6": "定理~54.6",
    "Proposition~47.6": "命题~47.6",
    "Proposition~9.8": "命题~9.8",
    "Definition~11.2": "定义~11.2",
    "Corollary~10.9": "推论~10.9",
    "Theorem~13.1": "定理~13.1",
    "Section~9.5": "第~9.5~节",
    "Lemma~36.5": "引理~36.5",
    "Proposition~4.2": "命题~4.2",
    "(45.1)": "(45.1)",
    "Definition~45.1": "定义~45.1",
    "Lemma~45.6": "引理~45.6",
    "Theorems~45.5 and~46.3": "定理~45.5 和~46.3",
    "II, \\S1, (1)--(2), pp.~26--28": "II，\\S1，(1)--(2)，第~26--28~页",
    "p.~2, series after (4)": "第~2~页，(4) 之后的级数",
    "\\S\\S2.1--2.2, Lemma~2.4 and (4)": "\\S\\S2.1--2.2，引理~2.4 和~(4)",
    "Theorem~5.13": "定理~5.13",
    "Proposition~55.8": "命题~55.8",
    "Proposition~4.10": "命题~4.10",
    "Definition~58.5": "定义~58.5",
    "(58.8)": "(58.8)",
    "Lemma~2.5": "引理~2.5",
    "Propositions~4.10 and~4.6": "命题~4.10 和~4.6",
    "(66.2)": "(66.2)",
    "Theorem~9.18": "定理~9.18",
    "Theorem~5.2(i)": "定理~5.2(i)",
    "Introduction, \\S5, and II.3.1--2": "引言、\\S5 及 II.3.1--2",
    "Lemma~B.1.4(i) and Remark~B.1.5": "引理~B.1.4(i) 和注~B.1.5",
    "Proposition~3.6": "命题~3.6",
    "Theorems~28.5 and~29.2": "定理~28.5 和~29.2",
    "Theorem~29.2(3)": "定理~29.2(3)",
    "Theorem~83.8": "定理~83.8",
    "Lemma~83.6": "引理~83.6",
    "Proposition~83.7": "命题~83.7",
    "\\S87.1": "\\S87.1",
    "Theorem~29.2": "定理~29.2",
    "Proposition~2.4": "命题~2.4",
    "Proposition~70.12": "命题~70.12",
    "Theorem~30.7": "定理~30.7",
    "Proposition~70.7": "命题~70.7",
    "Section~70": "第~70~节",
    "Theorem~30.7(1)": "定理~30.7(1)",
    "Definition~70.4": "定义~70.4",
    "(70.1)": "(70.1)",
    "Theorem~27.3": "定理~27.3",
    "Section~27": "第~27~节",
    "Proposition~70.13": "命题~70.13",
    "Theorem~69.13(1)": "定理~69.13(1)",
    "Theorem~69.13": "定理~69.13",
    "Corollary~11.9": "推论~11.9",
    "Theorem~11.11": "定理~11.11",
    "Theorem~69.7": "定理~69.7",
    "Section~69": "第~69~节",
    "Proposition~7.5": "命题~7.5",
    "Theorem~28.5": "定理~28.5",
    "(2.3)": "(2.3)",
    "Proposition~3.1": "命题~3.1",
    "Section~3": "第~3~节",
    "\\S\\S1.4, 2.2--2.3": "\\S\\S1.4、2.2--2.3",
    "(3.4)": "(3.4)",
    "Theorem~2.2(i)": "定理~2.2(i)",
    "Section~4.2(iv), pp.~16--17 of the author's text": "作者文本第~4.2(iv)~节，第~16--17~页",
    "\\S2.6": "\\S2.6",
    "arXiv v3, Lemma~4.2 and proof of Theorem~4.3": "arXiv v3，引理~4.2 和定理~4.3 的证明",
    "(10.2.4)--(10.2.6)": "(10.2.4)--(10.2.6)",
    "Section~8.4": "第~8.4~节",
    "(8.1)": "(8.1)",
    "(10.2.7) and Proposition~10.2.8": "(10.2.7) 和命题~10.2.8",
    "Proposition~10.2.6": "命题~10.2.6",
    "Definition~3.2": "定义~3.2",
    "Definition~5.3": "定义~5.3",
    "Theorem~5.4": "定理~5.4",
    "Theorem~25.11(iv)": "定理~25.11(iv)",
    "Theorem~25.11(i)": "定理~25.11(i)",
    "Definition~7.3": "定义~7.3",
    "Lemma~7.2": "引理~7.2",
    "Proposition~2.5": "命题~2.5",
    "Lemma~87.2": "引理~87.2",
    "Proposition~5.1": "命题~5.1",
    "Theorems~1 and 4": "定理~1 和~4",
    "proof of Theorem~1, pp.~557--558": "定理~1 的证明，第~557--558~页",
    "Corollary~83.4": "推论~83.4",
    "Lemma~84.1": "引理~84.1",
    "Proposition~30.4": "命题~30.4",
    "Lemma~83.2": "引理~83.2",
    "Lemma~83.3": "引理~83.3",
    "Théorème~2.3.5(iii)": "定理~2.3.5(iii)",
    "Section~83.1": "第~83.1~节",
    "Section~29": "第~29~节",
    "Proposition~47.3(1)": "命题~47.3(1)",
    "Theorem~27.3(3)": "定理~27.3(3)",
    "Section~83.2": "第~83.2~节",
    "Theorems~29.2(1) and~11.11": "定理~29.2(1) 和~11.11",
    "Proposition~3.1(3)": "命题~3.1(3)",
    "Theorem~28.2": "定理~28.2",
    "(85.1)": "(85.1)",
    "(2.2)": "(2.2)",
    "Definitions~2.3 and~2.4": "定义~2.3 和~2.4",
    "(10.1.3.1)": "(10.1.3.1)",
    "(2.6)": "(2.6)",
    "(10.1.6.2)": "(10.1.6.2)",
    "Lemma~8.3": "引理~8.3",
    "proof of Theorem~6.1.2, (10)--(13)": "定理~6.1.2 的证明，(10)--(13)",
    "I, Corollary~5.4": "I，推论~5.4",
    "Theorem~2.2": "定理~2.2",
    "Section~2.1": "第~2.1~节",
    "Tags 0FD4 and 0FD9": "标签 0FD4 和 0FD9",
    "Section~13": "第~13~节",
    "Section~15": "第~15~节",
    "Section~30": "第~30~节",
    "Section~13.3": "第~13.3~节",
    "Section~13.2": "第~13.2~节",
    "II.3.1--2, Lemma~B.1.4(i) and Remark~B.1.5": "II.3.1--2，引理~B.1.4(i) 和注~B.1.5",
    "beginning of Section~3.3": "第~3.3~节开头",
    "Section~83": "第~83~节",
    "Theorem~27.3(4)": "定理~27.3(4)",
    "Theorem~30.7(2)": "定理~30.7(2)",
    "Corollary~42.6": "推论~42.6",
    "Section~3.3": "第~3.3~节",
    "Definition~3.5": "定义~3.5",
    "Definition~3.3": "定义~3.3",
    "Proposition~6": "命题~6",
    "Lemma~2.2": "引理~2.2",
    "Theorem~(1.9) and \\S2": "定理~(1.9) 和\\S2",
    "(2.4)": "(2.4)",
    "p.~195": "第~195~页",
    "Lemma~4.7": "引理~4.7",
    "Section~5": "第~5~节",
    "(5.4)": "(5.4)",
    "(4.6)": "(4.6)",
    "Theorem~5.3": "定理~5.3",
    "(86.1)": "(86.1)",
    "Proposition~54.5": "命题~54.5",
    "Theorem~74.8": "定理~74.8",
    "Proposition~79.6": "命题~79.6",
    "Corollary~79.7": "推论~79.7",
    "Theorem~84.3": "定理~84.3",
    "Lemma~3.4": "引理~3.4",
    "Theorem~64.6": "定理~64.6",
    "Proposition~90.1": "命题~90.1",
    "Chapter~VII, Corollary~5.11(i)--(ii)": "第~VII~章，推论~5.11(i)--(ii)",
    "(86.2)": "(86.2)",
    "Equation~(86.2)": "式~(86.2)",
    "(5.5)": "(5.5)",
    "Theorem~7.3": "定理~7.3",
    "IV, Section~2.2": "IV，第~2.2~节",
    "Theorem~3": "定理~3",
    "Section~8.1": "第~8.1~节",
    "Lemma~15.3": "引理~15.3",
    "Section~12": "第~12~节",
    "Definition~3.11": "定义~3.11",
    "Definition~3.13": "定义~3.13",
    "Theorem~57.3": "定理~57.3",
    "(12.1)": "(12.1)",
    "Lemma~11.5": "引理~11.5",
    "Lemma~12.2": "引理~12.2",
    "Theorem~14.2": "定理~14.2",
    "(3.2)": "(3.2)",
    "(15.1)": "(15.1)",
    "Section~15.2": "第~15.2~节",
    "(3.1)": "(3.1)",
    "Definition~57.1": "定义~57.1",
    "Theorem~8.3": "定理~8.3",
    "Section~8.6": "第~8.6~节",
    "Corollary~8.8": "推论~8.8",
    "Theorem~36.8": "定理~36.8",
    "Lemma~57.4": "引理~57.4",
    "Section~12.3": "第~12.3~节",
    "Lemma~3.5": "引理~3.5",
    "Proposition~3.7": "命题~3.7",
    "Lemma~15.5": "引理~15.5",
    "Proposition~11.3": "命题~11.3",
    "Proposition~11.4": "命题~11.4",
    "Lemma~57.2": "引理~57.2",
    "Theorem~10.1": "定理~10.1",
    "(11.1)": "(11.1)",
    "Section~11.2": "第~11.2~节",
    "Proposition~12.1": "命题~12.1",
    "Lemma~66.6": "引理~66.6",
    "Theorem~9.5": "定理~9.5",
    "Lemma~13.4": "引理~13.4",
    "(13.1)": "(13.1)",
    "Lemma~13.3": "引理~13.3",
    "Theorem~13.7": "定理~13.7",
    "(13.2)": "(13.2)",
    "Definition~60.2": "定义~60.2",
    "Theorem~88.2": "定理~88.2",
    "Proposition~12.12": "命题~12.12",
    "Section~60.3": "第~60.3~节",
    "Chapter~I, Section~10 and Chapter~IV, Section~2": "第~I~章，第~10~节和第~IV~章，第~2~节",
    "Lemma~60.13": "引理~60.13",
    "Korollar~2 following Satz~4": "定理~4 后的推论~2",
    "Chapter~13, p.~13-2": "第~13~章，第~13-2~页",
    "(90.1)": "(90.1)",
    "\\S1, p.~171": "\\S1，第~171~页",
    "(7), p.~362": "(7)，第~362~页",
    "Chapter~4 and Tables~1, 2 and~4": "第~4~章和表~1、2 和~4",
    "Section~20": "第~20~节",
    "Theorem~4.1, Equation~(14)": "定理~4.1，式~(14)",
    "Proof of Satz~5, pp.~362--363": "定理~5 的证明，第~362--363~页",
    "Chapter~IV, Lemma~3.8": "第~IV~章，引理~3.8",
    "Lemma~1.2": "引理~1.2",
    "Theorem~4.7 and Corollary~4.8": "定理~4.7 和推论~4.8",
    "Corollary~6 and its proof": "推论~6 及其证明",
    "Proposition~5": "命题~5",
    "main theorem with $k=0$": "$k=0$ 时的主定理",
    "Section~1.4, Proposition~2 and Theorem~3": "第~1.4~节，命题~2 和定理~3",
    "Theorem~6.4/1": "定理~6.4/1",
    "Tag 0E0N": "标签 0E0N",
    "pp.~202--203": "第~202--203~页",
    "Theorem~0.4": "定理~0.4",
    "Theorem~A": "定理~A",
    "Corollary~21.2": "推论~21.2",
    "Lemmas~5--6": "引理~5--6",
    "Equation~(7)": "式~(7)",
    "Section~3.2": "第~3.2~节",
    "Proposition~23.5": "命题~23.5",
    "Theorem~6.2": "定理~6.2",
    "Satz~4 and Korollar~2": "定理~4 和推论~2",
    "Theorem~4": "定理~4",
    "pp.~279--281": "第~279--281~页",
    "pp.~274--275, 279": "第~274--275、279~页",
    "Theorem~2.3": "定理~2.3",
    "Theorem~2.5 and the remark after Theorem~2.6": "定理~2.5 和定理~2.6 之后的注",
    "p.~145, Equations~(3)--(4)": "第~145~页，式~(3)--(4)",
    "p.~1093": "第~1093~页",
    "Sections~6--7": "第~6--7~节",
    "pp.~212--213": "第~212--213~页",
    "pp.~30--33": "第~30--33~页",
    "Section~4": "第~4~节",
    "Theorem~2.18 in the author's version": "作者版本的定理~2.18",
    "Theorem~8.1": "定理~8.1",
    "end of Section~1": "第~1~节末尾",
    "proof of Theorem~1": "定理~1 的证明",
    "Satz~3": "定理~3",
    "Satz~4": "定理~4",
    "Introduction and Section~2.2": "引言和第~2.2~节",
    "Satz~3 and Korollar~2 after Satz~4": "定理~3 和定理~4 后的推论~2",
    "Korollar~1 following Satz~4": "定理~4 后的推论~1",
    "Definition~4 and Lemma~5 in the authors' version": "作者版本的定义~4 和引理~5",
    "Satz~3 and Korollar~1 after Satz~4": "定理~3 和定理~4 后的推论~1",
    "\\S2.4.2": "\\S2.4.2",
    "Lemma~25.1": "引理~25.1",
    "Proposition~2 and Section~10": "命题~2 和第~10~节",
    "pp.~543--544": "第~543--544~页",
    "p.~544": "第~544~页",
    "\\S6.1, Theorem~5": "\\S6.1，定理~5",
    "Proposition~II.1(ii)": "命题~II.1(ii)",
    "Corollary~21.4": "推论~21.4",
    "p.~7 and \\S1": "第~7~页和\\S1",
    "Section~23": "第~23~节",
    "Theorem~4.2": "定理~4.2",
    "Theorem~2.4": "定理~2.4",
    "Theorem~3.9": "定理~3.9",
    "Theorem~2.1 in arXiv v4": "arXiv v4 中的定理~2.1",
    "Theorem~4 and Proposition~5": "定理~4 和命题~5",
    "p.~761, proof of Theorem~1.2, (3.1)": "第~761~页，定理~1.2 的证明，(3.1)",
    "proof of Lemma~1, pp.~331--332": "引理~1 的证明，第~331--332~页",
    "Theorem~4.9": "定理~4.9",
    "(23.4)": "(23.4)"
}

FIGURE_TEXT = {
    "node[above] {weight $e^{-z(t_b-t_a)}$}": "node[above] {权 $e^{-z(t_b-t_a)}$}",
    "node[above] {degree $n$}": "node[above] {次数 $n$}",
    "node[below] at (4.5,0) {middle third}": "node[below] at (4.5,0) {中间三分之一}",
    "node[above] {entrance, $+(t_i-t_w)$}": "node[above] {入口，$+(t_i-t_w)$}",
    "node[above] {exit, $-(t_f-t_w)$}": "node[above] {出口，$-(t_f-t_w)$}",
    "node[right] {root time}": "node[right] {根时刻}",
    "node[midway,above=4pt] {coarse interval}": "node[midway,above=4pt] {粗区间}",
    "node[midway,below] {plateau for $M_j$, before margins}": "node[midway,below] {$M_j$ 的平台区（未加余量）}",
    "node at (0,.88) {Exponentiated potentials near zero}": "node at (0,.88) {零点附近的势函数取指数后}",
    "node at (8.2,.88) {Value at zero}": "node at (8.2,.88) {在零点的值}",
    "node[above,black] {periods and lattice factors}": "node[above,black] {周期与格因子}",
    "node[above,black] {evaluate at zero}": "node[above,black] {在零点求值}",
    "node[right,black,align=left] {divide by\\\\": "node[right,black,align=left] {除以\\\\",
    "node at (2,0) {One prime power}": "node at (2,0) {一个素数幂}",
    "node at (8,0) {One pole}": "node at (8,0) {一个极点}",
    "node at (2,-2.45) {Rank three if $a\\ne0$}": "node at (2,-2.45) {若 $a\\ne0$，则秩为三}",
    "node at (8,-2.45) {Rank at most one}": "node at (8,-2.45) {秩至多为一}",
    "node[text=teal!70!black,align=center] at (-.49,0) {known\\\\poles}": "node[text=teal!70!black,align=center] at (-.49,0) {已知\\\\极点}",
    "node[text=linkink,align=center] at (1.65,0) {Euler\\\\decay}": "node[text=linkink,align=center] at (1.65,0) {Euler\\\\衰减}",
    "node[left,align=right] {Observed\\\\residue}": "node[left,align=right] {观测到的\\\\留数}",
    "node[text=linkink] at (2.9,2.57) {Sampling in the \\(z\\)-plane}": "node[text=linkink] at (2.9,2.57) {在 \\(z\\) 平面上采样}",
    "node[text=linkink] at (.6,2.57) {Pole removal in the \\(w\\)-plane}": "node[text=linkink] at (.6,2.57) {在 \\(w\\) 平面上消去极点}",
    "node[right] {count to radius \\(1\\)}": "node[right] {半径 \\(1\\) 内计数}",
    "node[right] {subtract to \\(1/4\\)}": "node[right] {半径 \\(1/4\\) 内减去主部}",
    "node[right,text=black] {query to \\(1/8\\)}": "node[right,text=black] {半径 \\(1/8\\) 内查询}"
}

CITE = re.compile(r"\\cite\[([^]]+)\](?=\{)")
EVENT = re.compile(
    r"\\begin\{(equation\*?|align\*?|gather\*?|multline\*?|alignat\*?|tikzpicture|tabular\*?|longtable)\}.*?\\end\{\1\}"
    r"|\\\[.*?\\\]|(?<!\\)\$.*?(?<!\\)\$|\\\(.*?\\\)"
    r"|\\Crefrange\{[^{}]*\}\{[^{}]*\}|\\hyperref\[[^]]+\]"
    r"|\\(?:ref|Cref|cref|eqref|label|pageref|cite)\*?(?:\[[^]]*\])?\{[^{}]+\}"
    r"|\\(?:addtocounter|setcounter)\{[^{}]+\}\{[^{}]+\}"
    r"|\\(?:stepcounter|refstepcounter|begin|end)\{[^}]+\}"
    r"|\\(?:inConstruction|inComparison|inPeriods|inElliptic|inBSD|ixpair|href|hypertarget)\{[^{}]*\}\{[^{}]*\}"
    r"|\\(?:ixpage|ixhead|getpagerefnumber)\{[^{}]*\}"
    r"|\\(?:ixsubterm|ixterm|ixparent|hypertarget|phantomsection|footnotemark|footnotetext)\b"
    r"|\\(?:part|section|subsection|subsubsection|paragraph|caption|tableofcontents|qed|item|footnote|filbreak|par)\b",
    re.S,
)


def translate_markers(src):
    def locator(match):
        key = " ".join(match[1].split())
        if key not in LOCATORS:
            raise ValueError(f"Unreviewed reference locator in 0762: {key}")
        return r"\cite[" + LOCATORS[key] + "]"
    src = CITE.sub(locator, src)
    for en, zh in PREDICATES.items():
        src = src.replace(CITE.sub(locator, en), zh)
    for en, zh in FIGURE_TEXT.items():
        src = src.replace(en, zh)
    return src


def event_rows(src):
    """Compare all formula tokens in order with the surrounding references and counters."""
    return [[tuple(re.findall(r"\\[A-Za-z]+|\\.|[^\s]", m[0])) for m in EVENT.finditer(block)]
            for block in re.split(r"\n\s*\n", src.strip())]


def prepare(pa, a, pb, b):
    """Check the source and normalize reviewed text for comparison."""
    statement_aliases(pb)
    for source, pinned in LINKS.items():
        if pa.count(source) != 1 or pb.count(pinned) != 1:
            raise ValueError("0762 companion link or named destination rule changed")
        pa = pa.replace(source, pinned)
    for header in pa, pb:
        for declaration in (r"\author{OpenAI}", r"\date{}", r"\renewcommand{\thepart}{\Roman{part}}", RESERVE):
            if header.count(declaration) != 1:
                raise ValueError("0762 author, date, alias or numbering changed")
    if pb.count(r"\title{综合算术上同调 IV\\阿贝尔簇的 $L$ 函数}") != 1:
        raise ValueError("0762 title changed")
    for declaration in (r"\setcounter{tocdepth}{1}", r"\setcounter{secnumdepth}{3}",
                        r"\DeclareFontFamily{U}{rsfs}{\skewchar\font127}",
                        r"\DeclareFontShape{U}{rsfs}{m}{n}{<-6.5>rsfs5<6.5-8>rsfs7<8->rsfs10}{}",
                        r"\DeclareMathAlphabet{\mathscr}{U}{rsfs}{m}{n}"):
        if pb.count(declaration) != 1:
            raise ValueError("0762 math alphabet, contents or numbering changed")
    # ctexart places the field macros before the definition style.
    fields = "\n".join(r"\newcommand{\%s}{\mathbf %s}" % (c, c) for c in "RQZC")
    eq = r"\numberwithin{equation}{section}"
    style = r"\theoremstyle{definition}"
    if any(src.count(value) != 1 for src in (pa, pb) for value in (fields, eq, style)):
        raise ValueError("0762 field or equation declaration changed")
    # Three amsart helpers concern only printed contents. Check the actual ctexart format.
    toc = [
        "\\newcommand{\\partnumberbox}[1]{\\makebox[5.6em][l]{#1}}",
        "\\newcommand{\\sectionnumberbox}[1]{\\makebox[2.3em][r]{#1}}",
        "\\newcommand{\\tocreferences}{\\def\\l@section{\\@tocline{1}{7pt}{0pt}{}{}}}"
    ]
    for command in toc:
        if pa.count(command) != 1 or command in pb:
            raise ValueError("0762 original contents formatter changed")
        pa = pa.replace(command, "")
    if pb.count(r"\renewcommand*{\l@section}{\vskip 1.5pt\@dottedtocline{1}{1.25em}{2.4em}}") != 1:
        raise ValueError("0762 Chinese contents formatter changed")
    for name in ("claim", "convention", "construction", "notation", "assumption"):
        unused = r"\newtheorem{" + name + "}[theorem]{" + name.title() + "}"
        if any(unused in src for src in (pa, pb)) or any(r"\begin{" + name + "}" in body for body in (a, b)):
            raise ValueError("0762 unexpected statement environment: " + name)
    alias = r"\newcommand{\zhrefname}[2]{\crefname{#1}{#2}{#2}\Crefname{#1}{#2}{#2}}"
    if pb.count(alias) != 1:
        raise ValueError("0762 Chinese cross-reference format changed")
    pb = pb.replace(alias, "")
    if a.count(WRAPPER) != 1 or b.count(r"\maketitle") != 1:
        raise ValueError("0762 title wrapper changed")
    a = a.replace(WRAPPER + "\n", "").replace(
        "\\pdfbookmark[1]{Title and abstract}{cover}\n",
        "\\pdfbookmark[1]{题名与摘要}{cover}\n\\maketitle\n")
    if not all(b.count(x) == 1 for x in (r"\pdfbookmark[1]{目录}{contentsmark}",
                                          r"\pdfbookmark[1]{题名与摘要}{cover}",
                                          r"\section{引言}\label{intro}")):
        raise ValueError("0762 front matter changed")
    for en, zh in (("Companion papers", "配套论文"), ("Other references", "其他参考文献")):
        if b.count(r"\textit{" + zh + "}") != 1:
            raise ValueError("0762 bibliography heading changed")
        a = a.replace(r"\textit{" + en + "}", r"\textit{" + zh + "}")
    begin = r"\begin{thebibliography}"
    running = "\\markboth{术语索引}{术语索引}\n"
    guard = "\\par}\n\\nopagebreak[4]\n译名《"
    if b.count(running) != 1 or b.count(guard) != 12:
        raise ValueError("0762 index header or bibliography page break changed")
    b = b.replace(running, "").replace(guard, "\\par}\n译名《")
    index = r"\label{index:terms}"
    for marker, title, prefix in ((index, "术语索引", False), (begin, "参考文献", True)):
        command = r"\addcontentsline{toc}{section}{" + title + "}"
        pair = command + "\n" + marker if prefix else marker + "\n" + command
        if b.count(pair) != 1 or b.count(command) != 1:
            raise ValueError("0762 contents target missing: " + title)
        b = b.replace(pair, ("\n" if prefix else "") + marker)
    a = translate_markers(a)
    figures = figure_tokens(a)
    if len(figures) != 14 or figures != figure_tokens(b):
        raise ValueError("0762 TikZ token mismatch")
    left, right = (s.split(begin, 1)[0] for s in (a, b))
    check_index(left, right)
    # The translated captions of the fourteen internal links must be nonempty.
    def captions(src):
        return re.findall(r"\\hyperref\[([^#\]][^\]]*)\]\{([^{}]+)\}", src)
    original = captions(left)
    translated = captions(right)
    if (len(original) != 14 or [k for k,_ in translated] != [k for k,_ in original]
            or any(not re.search(r"[\u4e00-\u9fff]", t) for k,t in translated)):
        raise ValueError("0762 translated link or destination changed")
    index_titles(right)
    for position in (r"\S\ref{sec:measure-transfer}", r"\S\inPeriods{subsection}{92.1}"):
        if left.count(position) != 1 or right.count(position) != 1:
            raise ValueError("0762 section sign or target changed: " + position)
    ea, eb = map(event_rows, (left, right))
    if ea != eb:
        i = next((i for i, (x, y) in enumerate(zip(ea, eb), 1) if x != y),
                 min(len(ea), len(eb)) + 1)
        raise ValueError(f"0762 event mismatch in paragraph {i}")
    page = r"\newcommand{\ixpage}[1]{\hyperref[#1]{\pageref*{#1}}}"
    for source in (left, right):
        if source.count(page) != 1:
            raise ValueError("0762 index link macro changed")
        index_targets(source)
    a, b = (s.replace(page, r"\newcommand{\ixpage}[1]{}") for s in (a, b))
    b = verify_titles(a, b)
    return pa, a, pb, b


def index_titles(src):
    """Check headwords even when several terms are printed on one source line."""
    if src.count(r"\ixhead{A}") != 1:
        raise ValueError("0762 missing index start")
    body = src.split(r"\ixhead{A}")[1].split(r"\end{multicols}")[0]
    groups = re.split(r"(?=\\ix(?:parent|term|subterm|head)\{)", body)[1:]
    kinds = [g.split("{", 1)[0] for g in groups]
    counts = [kinds.count(tag) for tag in (r"\ixparent", r"\ixterm", r"\ixsubterm", r"\ixhead")]
    entries = [g.split("{", 1)[1].split(r"}{\ix", 1)[0].rstrip().removesuffix("}")
               for g in groups if not g.startswith(r"\ixhead")]
    names = [v for v in entries if not re.search(r"[\u4e00-\u9fff]", v)]
    if counts != [24, 150, 78, 23] or names != ["de Rham", "Frobenius", "Lie"]:
        raise ValueError("0762 missing Chinese index title")


def index_targets(src):
    index = src.split(r"\begin{multicols}")[-1].split(r"\end{multicols}")[0]
    labels = set(re.findall(r"\\label\{([^}]+)\}", src))
    pages = re.findall(r"\\ixpage\{([^}]+)\}", index)
    pairs = re.findall(r"\\ixpair\{([^}]+)\}\{([^}]+)\}", index)
    targets = set(pages) | {k for pair in pairs for k in pair}
    if len(pages) != 132 or len(pairs) != 98 or not targets <= labels:
        raise ValueError("0762 missing index page, pair or referenced label")
    return targets


def verify_titles(a, b):
    """Keep original bibliography and check both titles in compound entries."""
    pattern = r"(?m)^\\bibitem(?:\[[^]]*\])?\{([^}]+)\}"
    def refs(src):
        return re.split(pattern, src.split(r"\begin{thebibliography}")[1])[1:]
    en, zh = refs(a), refs(b)
    if len(en) != 286 or en[::2] != zh[::2]:
        raise ValueError("0762 bibliography keys changed")
    line = re.compile(r"(?m)^译名《([^》\n]+)》。(?:(载于|另见)《([^》\n]+)》)?([^\n]*)$")
    def math(src):
        return [re.findall(r"\\[A-Za-z]+|\\.|[^\s]", m[0])
                for m in re.finditer(r"(?<!\\)\$.*?(?<!\\)\$|\\\(.*?\\\)", src, re.S)]
    for key, x, y in zip(en[::2], en[1::2], zh[1::2]):
        found = line.findall(y)
        if len(found) != 1 or line.sub("", y).split() != x.split():
            raise ValueError("0762 original bibliography altered: " + key)
        title, conjunction, work, note = found[0]
        books = ("AchterCM", "BK", "DeligneValues", "DenMot", "DenHeight", "IllusiePisa",
                 "MazurTateHeight", "Mezzarobba", "TateAlgorithm", "TateDivisible", "WaldTwist")
        kind = "载于" if key in books else ""
        if (kind != conjunction or not re.search(r"[\u4e00-\u9fff]", title)
                or (kind and not re.search(r"[\u4e00-\u9fff]", work))
                or math(title + " " + work + " " + note) != math(x)
                or re.search(r"\\(?:input|include|cite|label|ref|url|href)\b", note)):
            raise ValueError("0762 Chinese title or title math changed: " + key)
    # The shared checker expects just the first title on its own line.
    return line.sub(lambda m: "译名《" + m[1] + "》。", b)
