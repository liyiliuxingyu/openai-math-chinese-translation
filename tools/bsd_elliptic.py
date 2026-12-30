"""Structural checks for the 25 December edition of paper 0761."""
import re

from artin_interpolation import WRAPPER
from bsd_equivariant import check_index, figure_tokens, statement_aliases

COMPANIONS = {
    "\\newcommand{\\inConstruction}[2]{\\href{../Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/paper.pdf\\##1.#2}{#2}}": "\\newcommand{\\inConstruction}[2]{\\href{https://raw.githubusercontent.com/openai/math/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/paper.pdf\\#nameddest=#1.#2}{#2}}",
    "\\newcommand{\\inComparison}[2]{\\href{../Synthetic-arithmetic-cohomology-II-Comparison-to-Galois-cohomology-December-25-2026/paper.pdf\\##1.#2}{#2}}": "\\newcommand{\\inComparison}[2]{\\href{https://raw.githubusercontent.com/openai/math/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-II-Comparison-to-Galois-cohomology-December-25-2026/paper.pdf\\#nameddest=#1.#2}{#2}}",
    "\\newcommand{\\inPeriods}[2]{\\href{../Synthetic-arithmetic-cohomology-III-Periods-heights-and-regulators-December-25-2026/paper.pdf\\##1.#2}{#2}}": "\\newcommand{\\inPeriods}[2]{\\href{https://raw.githubusercontent.com/openai/math/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-III-Periods-heights-and-regulators-December-25-2026/paper.pdf\\#nameddest=#1.#2}{#2}}",
}

PREDICATES = {
    "\\text{in }L^1_{\\rm loc}(\\C)": "\\text{在 }L^1_{\\rm loc}(\\C)\\text{ 中}",
    "\\text{in }L^1_{\\rm loc}(O)": "\\text{在 }L^1_{\\rm loc}(O)\\text{ 中}",
    "(\\Cref{sp:tt:shift}).": "(\\text{\\Cref{sp:tt:shift}}).",
    "\\text{harmonic near zero with value}": "\\text{ 在零点附近调和，在零点的值为 }",
    "{central value}": "{中心值}",
    "{values at positive twists}": "{正扭曲处的值}",
    "\\text{for every }t=t_r-t_s\\text{ on the edge support}": "\\text{对边的支集上的每个 }t=t_r-t_s\\text{ 均成立}",
    "\\sum_{\\rm clips}": "\\sum_{\\text{截取窗口}}",
    "B_{2,\\rm clip}": "B_{2,\\text{截取窗口}}",
    "\\text{at cost at most }": "\\text{所需代价至多为 }",
    "\\text{and}": "\\text{且}",
    "\\text{or}": "\\text{或}",
    "\\text{for all }": "\\text{对所有 }",
    "\\text{ on primaries}": "\\text{（对主因子）}",
    "\\text{ on duals}": "\\text{（对对偶因子）}",
    "\\text{for each occurrence }": "\\text{对每次出现的因子 }",
    "{inclusion}": "{包含映射}",
    "{match on the slice}": "{在切片上匹配}",
    "\\text{degree}": "\\text{次数}",
    "\\text{if each designated window has support in }": "\\text{若每个指定窗口的支集都包含在 }",
    "\\text{if one designated window has support disjoint from }": "\\text{若有一个指定窗口的支集避开 }",
    "\\text{ positive}": "\\text{ 均为正顶点}",
    "\\text{ negative}": "\\text{ 均为负顶点}",
    "\\text{on }D_i": "\\text{在 }D_i\\text{ 上}",
    "\\text{on }ca": "\\text{在 }ca\\text{ 上}",
    "\\text{ for all }": "\\text{ 对所有 }",
    "\\text{if all designated supports lie in their inner intervals}": "\\text{若所有指定支集都包含在各自的内区间中}",
    "\\text{if one designated support misses its outer interval}": "\\text{若有一个指定支集与其外区间不相交}",
    "\\text{in the first summand}": "\\text{在第一个直和项中}",
    "{input};": "{输入};",
    "{output};": "{输出};",
    "\\text{on }Y.": "\\text{在 }Y\\text{ 上}.",
    "\\text{cusps}": "\\text{尖点集}",
    "{\\small restriction}": "{\\small 限制}",
    "{\\small Tate expansion}": "{\\small Tate 展开}",
    "Factor in $r_{E,n}$ & Real calculation & $p$-adic calculation": "$r_{E,n}$ 中的因子 & 实素位处的计算 & $p$ 进计算",
    "Residue of $\\Gamma$ at $1-n$ and value at $1+n$": "$\\Gamma$ 在 $1-n$ 处的留数及在 $1+n$ 处的值",
    "Filtration jumps $-n,-n-1$": "滤过在 $-n,-n-1$ 处跳跃",
    "Conductor in the functional equation": "函数方程中的导子",
    "Local epsilon factor $\\pm p^{-n v_p(N)}$": "局部 epsilon 因子 $\\pm p^{-n v_p(N)}$",
    "Euler factors omitted at $S$": "在 $S$ 处略去的 Euler 因子",
    "Factors at $S_p\\setminus S$ cancel": "$S_p\\setminus S$ 处的因子相消",
    "$y\\wedge x$ generates $\\det H_B$": "$y\\wedge x$ 生成 $\\det H_B$",
    "$j(y)$ uses the primitive real invariant": "$j(y)$ 使用本原实不变元",
    "\\text{with equality if $p$ splits.}": "\\text{若 $p$ 分裂则等号成立。}",
    "\\text{for every }v": "\\text{对每个 }v",
    "\\text{even}": "\\text{为偶数}",
    "\\text{odd}": "\\text{为奇数}",
    "\\text{Place}": "\\text{素位}",
    "\\text{Lie volume shift for $f$}": "\\text{$f$ 引起的李代数体积变化}",
    "\\text{Local factor of $U$ at $1$}": "\\text{$U$ 在 $1$ 处的局部因子}",
    "\\text{omitted}": "\\text{略去}",
    "\\text{if $A$ is additive at two}": "\\text{若 $A$ 在二处有加性约化}",
    "\\text{Interval for }H(T)": "H(T)\\text{ 的区间}",
    "\\text{Primes counted}": "\\text{已计点的素数}",
    "\\text{None}": "\\text{无}",
    "\\mathrm{difference}": "\\text{取差}",
}

LOCATORS = {
    "p.~107": "第~107~页",
    "p.~416, (A)": "第~416~页，(A)",
    "Section~1, (A) and (B), pp.~416, 419--420": "第~1~节，(A) 和 (B)，第~416、419--420~页",
    "p.~95, after problem (a)": "第~95~页，问题 (a) 之后",
    "p.~420": "第~420~页",
    "Theorem~5.2": "定理~5.2",
    "Theorem~1": "定理~1",
    "Theorem~A": "定理~A",
    "Theorem~1.1": "定理~1.1",
    "Table~1": "表~1",
    "Theorem~\\inPeriods{theorem}{1.1}": "定理~\\inPeriods{theorem}{1.1}",
    "Theorem~5.1": "定理~5.1",
    "Section~\\inConstruction{subsection}{6.1}": "第~\\inConstruction{subsection}{6.1}~节",
    "p.~7": "第~7~页",
    "Section~1": "第~1~节",
    "Definition~\\inConstruction{theorem}{11.8} and Lemma~\\inConstruction{theorem}{11.9}": "定义~\\inConstruction{theorem}{11.8} 和引理~\\inConstruction{theorem}{11.9}",
    "Definition~\\inConstruction{theorem}{1.1}": "定义~\\inConstruction{theorem}{1.1}",
    "Section~\\inPeriods{subsection}{7.1}": "第~\\inPeriods{subsection}{7.1}~节",
    "Proposition~\\inPeriods{theorem}{87.1}": "命题~\\inPeriods{theorem}{87.1}",
    "Section~\\inPeriods{section}{86}": "第~\\inPeriods{section}{86}~节",
    "Definition~\\inComparison{theorem}{58.8}": "定义~\\inComparison{theorem}{58.8}",
    "Proposition~\\inComparison{theorem}{58.9}": "命题~\\inComparison{theorem}{58.9}",
    "Proposition~\\inPeriods{theorem}{86.4}": "命题~\\inPeriods{theorem}{86.4}",
    "Section~\\inPeriods{subsection}{87.1}": "第~\\inPeriods{subsection}{87.1}~节",
    "Theorem~\\inPeriods{theorem}{1.2}": "定理~\\inPeriods{theorem}{1.2}",
    "Proposition~\\inPeriods{theorem}{90.1}": "命题~\\inPeriods{theorem}{90.1}",
    "Section~\\inPeriods{subsection}{7.5}": "第~\\inPeriods{subsection}{7.5}~节",
    "Section~\\inPeriods{section}{61}": "第~\\inPeriods{section}{61}~节",
    "Corollary~\\inPeriods{theorem}{83.9}": "推论~\\inPeriods{theorem}{83.9}",
    "(\\inPeriods{equation}{84.1})": "(\\inPeriods{equation}{84.1})",
    "Section~\\inPeriods{section}{87}": "第~\\inPeriods{section}{87}~节",
    "Corollary~8.3": "推论~8.3",
    "Theorem~1.2": "定理~1.2",
    "pp.~543--544": "第~543--544~页",
    "Section~\\inPeriods{subsection}{91.1}": "第~\\inPeriods{subsection}{91.1}~节",
    "Theorem~A and Remark~(3), pp.~527--528": "定理~A 和注~(3)，第~527--528~页",
    "pp.~543--545": "第~543--545~页",
    "p.~449": "第~449~页",
    "Ch.~V, (2.1)": "第~V~章，(2.1)",
    "p.~436": "第~436~页",
    "p.~447": "第~447~页",
    "Theorem~A$'$": "定理~A$'$",
    "Theorem~1.5": "定理~1.5",
    "Theorem~17.4(3)": "定理~17.4(3)",
    "Theorems~1 and~2(a)": "定理~1 和~2(a)",
    "Theorem~1.6": "定理~1.6",
    "Theorem~1.2.1": "定理~1.2.1",
    "Corollary~2": "推论~2",
    "Theorem~1.3": "定理~1.3",
    "Theorem~1.7": "定理~1.7",
    "Theorem~10.12, Example~1": "定理~10.12，例~1",
    "Table~1, p.~116": "表~1，第~116~页",
    "Theorem~1.1 and Corollary~1.2": "定理~1.1 和推论~1.2",
    "Section~2.6": "第~2.6~节",
    "Conjecture~2.8": "猜想~2.8",
    "Conjecture~5.15 for weights at most $-3$, and pp.~382--383 for weight $-1$": "权至多为 $-3$ 时见猜想~5.15，权为 $-1$ 时见第~382--383~页",
    "\\S4.3, Conjecture~4": "\\S4.3，猜想~4",
    "Section~4, p.~181": "第~4~节，第~181~页",
    "Section~4, p.~9": "第~4~节，第~9~页",
    "Theorem~6.1": "定理~6.1",
    "Section~2": "第~2~节",
    "Theorem~5.17": "定理~5.17",
    "Theorem~7.3 and Section~8.1": "定理~7.3 和第~8.1~节",
    "Conjecture~12.10": "猜想~12.10",
    "Theorem~91.1": "定理~91.1",
    "Corollary~26.6": "推论~26.6",
    "Proposition~86.4": "命题~86.4",
    "Proposition~87.1": "命题~87.1",
    "Section~61.1": "第~61.1~节",
    "Proposition~70.9": "命题~70.9",
    "Theorem~78.6": "定理~78.6",
    "Section~78": "第~78~节",
    "Theorem~36.8": "定理~36.8",
    "Definition~11.6": "定义~11.6",
    "Definition~11.7": "定义~11.7",
    "Definition~12.1": "定义~12.1",
    "Section~7.3": "第~7.3~节",
    "Theorem~50.2": "定理~50.2",
    "Section~50.1": "第~50.1~节",
    "Proposition~33.3": "命题~33.3",
    "Theorem~32.7": "定理~32.7",
    "Lemma~37.3": "引理~37.3",
    "Theorem~32.7(ii)": "定理~32.7(ii)",
    "Lemma~55.9": "引理~55.9",
    "Theorem~24.2": "定理~24.2",
    "Proposition~33.1": "命题~33.1",
    "Definition~55.2": "定义~55.2",
    "Proposition~55.8": "命题~55.8",
    "Lemma~55.3": "引理~55.3",
    "Theorem~40.5": "定理~40.5",
    "(48.1)": "(48.1)",
    "Lemma~33.10": "引理~33.10",
    "(50.1)": "(50.1)",
    "Propositions~4.6 and~4.10": "命题~4.6 和~4.10",
    "(48.2)": "(48.2)",
    "Corollary~36.9": "推论~36.9",
    "Lemma~78.2": "引理~78.2",
    "Lemma~56.1": "引理~56.1",
    "Lemma~56.3": "引理~56.3",
    "Equation~(78.2)": "式~(78.2)",
    "Corollary~76.3": "推论~76.3",
    "(78.2)": "(78.2)",
    "Section~60": "第~60~节",
    "Lemma~88.3": "引理~88.3",
    "Section~7.5": "第~7.5~节",
    "Theorem~37.9": "定理~37.9",
    "Lemma~6.4": "引理~6.4",
    "Proposition~11.17": "命题~11.17",
    "Lemma~37.4": "引理~37.4",
    "Lemma~11.21": "引理~11.21",
    "Corollary~37.10": "推论~37.10",
    "Theorem~11.23": "定理~11.23",
    "Theorem~35.6": "定理~35.6",
    "Proposition~34.4": "命题~34.4",
    "Theorem~24.2(3)": "定理~24.2(3)",
    "Lemma~9.7": "引理~9.7",
    "Section~87.1": "第~87.1~节",
    "Section~61": "第~61~节",
    "Proposition~86.1": "命题~86.1",
    "Proposition~64.5": "命题~64.5",
    "Corollary~86.5": "推论~86.5",
    "Sections~2, 4 and~60": "第~2、4 和~60~节",
    "Definition~57.1": "定义~57.1",
    "Proposition~4.8": "命题~4.8",
    "Lemma~2.5": "引理~2.5",
    "Section~55": "第~55~节",
    "Proposition~4.6": "命题~4.6",
    "(58.8)": "(58.8)",
    "Proposition~58.9": "命题~58.9",
    "Theorem~58.12": "定理~58.12",
    "Lemma~58.11": "引理~58.11",
    "Theorem~60.11": "定理~60.11",
    "Lemma~4.4": "引理~4.4",
    "Corollary~60.15": "推论~60.15",
    "Lemma~60.4": "引理~60.4",
    "Lemma~60.14": "引理~60.14",
    "Lemma~57.2": "引理~57.2",
    "Section~60.1": "第~60.1~节",
    "Proposition~2.4": "命题~2.4",
    "Proposition~4.10": "命题~4.10",
    "Corollary~4.11": "推论~4.11",
    "Proposition~9.8": "命题~9.8",
    "Section~68": "第~68~节",
    "Section~1, p.~53": "第~1~节，第~53~页",
    "Section~7.2": "第~7.2~节",
    "Section~70": "第~70~节",
    "Definition~7.12": "定义~7.12",
    "Theorem~26.5": "定理~26.5",
    "Definitions~7.9 and~7.12": "定义~7.9 和~7.12",
    "(70.2)": "(70.2)",
    "Lemma~70.15": "引理~70.15",
    "Corollary~8.13": "推论~8.13",
    "(70.1)": "(70.1)",
    "Proposition~70.13": "命题~70.13",
    "Proposition~70.12": "命题~70.12",
    "Lemma~70.18": "引理~70.18",
    "Definition~11.2": "定义~11.2",
    "Corollary~11.20": "推论~11.20",
    "Lemma~11.19": "引理~11.19",
    "Lemma~26.5": "引理~26.5",
    "Section~26": "第~26~节",
    "Proposition~12.12": "命题~12.12",
    "Section~12.3": "第~12.3~节",
    "Section~55.2": "第~55.2~节",
    "Sections~55--57": "第~55--57~节",
    "Proposition~11.18": "命题~11.18",
    "Lemma~36.5": "引理~36.5",
    "Lemma~12.6": "引理~12.6",
    "Section~72": "第~72~节",
    "Proposition~72.9": "命题~72.9",
    "Definition~72.1": "定义~72.1",
    "Lemma~73.1": "引理~73.1",
    "Lemma~12.3": "引理~12.3",
    "Definition~11.5": "定义~11.5",
    "Theorem~5.13": "定理~5.13",
    "Lemma~11.16": "引理~11.16",
    "Lemma~72.7": "引理~72.7",
    "Lemma~72.5": "引理~72.5",
    "Lemma~72.2": "引理~72.2",
    "Lemma~72.10": "引理~72.10",
    "Definition~72.8": "定义~72.8",
    "Lemma~11.25": "引理~11.25",
    "Example~3.2(a)": "例~3.2(a)",
    "Lemma~72.3": "引理~72.3",
    "Theorem~11.8": "定理~11.8",
    "Lemma~32.3": "引理~32.3",
    "Proposition~36.6": "命题~36.6",
    "Lemma~36.3": "引理~36.3",
    "Lemma~76.1": "引理~76.1",
    "Section~13": "第~13~节",
    "Theorem~13.7": "定理~13.7",
    "Lemma~13.6": "引理~13.6",
    "Section~6": "第~6~节",
    "Theorem~33.9": "定理~33.9",
    "Lemma~66.4": "引理~66.4",
    "Theorem~57.3": "定理~57.3",
    "Lemma~57.4": "引理~57.4",
    "Lemma~57.5": "引理~57.5",
    "Lemma~13.4": "引理~13.4",
    "Lemma~50.1": "引理~50.1",
    "Definition~13.3": "定义~13.3",
    "Lemma~66.1": "引理~66.1",
    "Lemma~66.6": "引理~66.6",
    "Definition~13.2": "定义~13.2",
    "Definition~7.9": "定义~7.9",
    "proof of Theorem~2.1, pp.~2--3": "定理~2.1 的证明，第~2--3~页",
    "Definition~9.2(2)": "定义~9.2(2)",
    "Lemma~55.3(1)": "引理~55.3(1)",
    "Theorem~25.11": "定理~25.11",
    "Theorem~26.6": "定理~26.6",
    "Section~24": "第~24~节",
    "Lemma~1": "引理~1",
    "Proposition~90.1": "命题~90.1",
    "Theorems~12.5, 13.4 and, for CM, Proposition~15.21": "定理~12.5、13.4，复乘情形另见命题~15.21",
    "Section~5.1": "第~5.1~节",
    "Section~3.2, pp.~13--14": "第~3.2~节，第~13--14~页",
    "Sections~5.6--5.7, especially Section~5.7": "第~5.6--5.7~节，尤其是第~5.7~节",
    "Section~3.1, pp.~12--13": "第~3.1~节，第~12--13~页",
    "Theorem~4.1.1 and Remark~4.1.2": "定理~4.1.1 和注~4.1.2",
    "Definitions~3.2.1--3.2.2 and Theorem~3.2.3": "定义~3.2.1--3.2.2 和定理~3.2.3",
    "Section~4.1 and Lemma~4.1": "第~4.1~节 和引理~4.1",
    "Theorem~A, (2) and (6)": "定理~A，(2) 和(6)",
    "Sections~3.6--3.7": "第~3.6--3.7~节",
    "Proposition~1.12(1) and Definition~1.14": "命题~1.12(1) 和定义~1.14",
    "Section~7.5.1": "第~7.5.1~节",
    "Definition~7.14": "定义~7.14",
    "Corollary~8.8": "推论~8.8",
    "(84.1)": "(84.1)",
    "Definition~4.4.3 and Remark~4.4.4": "定义~4.4.3 和注~4.4.4",
    "Proposition~4.4.5": "命题~4.4.5",
    "Proposition~4.3.3": "命题~4.3.3",
    "Sections~4.3--4.4": "第~4.3--4.4~节",
    "Sections~2.3 and~4.4": "第~2.3~节和第~4.4~节",
    "Lemma~5.3.1": "引理~5.3.1",
    "(5.8.2)": "(5.8.2)",
    "Chapters~5--6": "第~5--6~章",
    "Sections~5.0--5.1": "第~5.0--5.1~节",
    "Sections~1--2": "第~1--2~节",
    "Proposition~4.2": "命题~4.2",
    "Proposition~5.2": "命题~5.2",
    "p.~29, proof of Proposition~4.4": "第~29~页，命题~4.4 的证明",
    "(5.2.2) and Theorem~6.6(1)": "(5.2.2) 和定理~6.6(1)",
    "Theorem~9.5": "定理~9.5",
    "Section~10.11": "第~10.11~节",
    "Sections~4.3 and~8.7(1)": "第~4.3~节及第~8.7~节第~(1)~项",
    "Proposition~4.3, (K2)--(K3)": "命题~4.3，(K2)--(K3)",
    "Lemma~5.3": "引理~5.3",
    "(8.4.3)": "(8.4.3)",
    "Section~4.2": "第~4.2~节",
    "Proposition~1.3(2)": "命题~1.3(2)",
    "Equation~(K4)": "式~(K4)",
    "Proposition~5.4": "命题~5.4",
    "Equation~(K5)": "式~(K5)",
    "Lemma~1.7(1) and Section~1.8": "引理~1.7(1) 和第~1.8~节",
    "Sections~5.5 and~8.9": "第~5.5~节和第~8.9~节",
    "pp.~29--30": "第~29--30~页",
    "proof of Proposition~4.4": "命题~4.4 的证明",
    "proof of Proposition~5.2": "命题~5.2 的证明",
    "Proposition~1.3(1)(ii),(4)": "命题~1.3(1)(ii)、(4)",
    "Sections~2.8--2.9 and~4.9": "第~2.8--2.9~节和第~4.9~节",
    "Proposition~10.2.1 and Sections~10.3--10.4": "命题~10.2.1 和第~10.3--10.4~节",
    "Theorem~4.7.1": "定理~4.7.1",
    "Proposition~3.3.5": "命题~3.3.5",
    "Definition~2.5.3 and Lemma~5.1.6": "定义~2.5.3 和引理~5.1.6",
    "Theorem~5.2.2": "定理~5.2.2",
    "Lemma~5.1.7": "引理~5.1.7",
    "Theorem~3.2.3": "定理~3.2.3",
    "Lemmas~10.3.1 and~10.4.2--3": "引理~10.3.1 和~10.4.2--3",
    "Proposition~1.3(3)": "命题~1.3(3)",
    "proof of Proposition~4.3": "命题~4.3 的证明",
    "Proposition~10.2.1 and Corollary~10.3.1": "命题~10.2.1 和推论~10.3.1",
    "Lemma~10.3.2 and proof": "引理~10.3.2 及其证明",
    "Sections~8.9, 9.6--9.7, 13.7 and 13.9--13.12": "第~8.9、9.6--9.7、13.7 和~13.9--13.12~节",
    "(8.1.1)": "(8.1.1)",
    "Sections~4.3--4.4 and~8.7": "第~4.3--4.4~节和第~8.7~节",
    "Sections~10.6--10.9": "第~10.6--10.9~节",
    "Section~10.13": "第~10.13~节",
    "Proposition~1.3": "命题~1.3",
    "Proposition~1.3(1)(ii)": "命题~1.3(1)(ii)",
    "Proposition~10.12": "命题~10.12",
    "Sections~8.4 and~10.9": "第~8.4~节和第~10.9~节",
    "Section~1.8": "第~1.8~节",
    "Sections~8.4 and~10.12": "第~8.4~节和第~10.12~节",
    "p.~31": "第~31~页",
    "Sections~3.2 and~4.2": "第~3.2~节和第~4.2~节",
    "(10.9.5), p.~197": "(10.9.5)，第~197~页",
    "(10.9.4)": "(10.9.4)",
    "Theorem~4.3.1": "定理~4.3.1",
    "Sections~5.1, 5.5.18, 5.5.23, 5.5.26": "第~5.1、5.5.18、5.5.23、5.5.26~节",
    "Section~10.8": "第~10.8~节",
    "Sections~10.5--10.6, p.~194": "第~10.5--10.6~节，第~194~页",
    "Section~10.7": "第~10.7~节",
    "Section~2.4": "第~2.4~节",
    "Section~2.1": "第~2.1~节",
    "Sections~2.1.2, 2.2.3--5": "第~2.1.2、2.2.3--5~节",
    "Proposition~2.3.3": "命题~2.3.3",
    "Sections~10.4--5, (10.9.1--3)": "第~10.4--5~节，(10.9.1--3)",
    "Sections~2.1.11--12": "第~2.1.11--12~节",
    "(3.6.1)": "(3.6.1)",
    "Section~2.1.2": "第~2.1.2~节",
    "Section~2.1.6": "第~2.1.6~节",
    "Lemma~4.2.6": "引理~4.2.6",
    "\\S5.5.19": "\\S5.5.19",
    "(11.9.1)--(11.9.2), p.~211": "(11.9.1)--(11.9.2)，第~211~页",
    "Proposition~11.7, Sections~11.8--11.10": "命题~11.7，第~11.8--11.10~节",
    "Section~11.4, p.~207": "第~11.4~节，第~207~页",
    "(3.1.2), (3.3.8--9), Theorem~4.1.2": "(3.1.2)，(3.3.8--9)，定理~4.1.2",
    "pp.~216--217": "第~216--217~页",
    "Theorem~4.1.3 and Section~5.1": "定理~4.1.3 和第~5.1~节",
    "4.1.1": "4.1.1",
    "Propositions~4.4.1 and 7.1.3(2)": "命题~4.4.1 和~7.1.3(2)",
    "(3.3.3)--(3.3.8), proof of Lemma~3.4.4, pp.~864--865": "(3.3.3)--(3.3.8)，引理~3.4.4 的证明，第~864--865~页",
    "Section~5.2": "第~5.2~节",
    "Lemmas~5.2.1--2": "引理~5.2.1--2",
    "(6.1.1), Proposition~6.1.4": "(6.1.1)，命题~6.1.4",
    "pp.~348, 350--351": "第~348、350--351~页",
    "(3.1.2)": "(3.1.2)",
    "Proposition~5.4.1(1), p.~351, final sentence": "命题~5.4.1(1)，第~351~页末句",
    "proof of Proposition~4.8.4, p.~887": "命题~4.8.4 的证明，第~887~页",
    "(3.3.6)--(3.3.8), Theorem~3.3.7": "(3.3.6)--(3.3.8)，定理~3.3.7",
    "Proposition~6.1.4, p.~355": "命题~6.1.4，第~355~页",
    "(3.1.3)": "(3.1.3)",
    "Sections~1.3--1.4, 1.6--1.9": "第~1.3--1.4、1.6--1.9~节",
    "Sections~2.1.6, 2.1.11--13": "第~2.1.6、2.1.11--13~节",
    "Proposition~3.6, (3.6.1)": "命题~3.6，(3.6.1)",
    "Section~10.1": "第~10.1~节",
    "Sections~9.3--4, 10.4": "第~9.3--4、10.4~节",
    "Theorem~3.8(i)--(ii), Remark~3.9": "定理~3.8(i)--(ii)，注~3.9",
    "Theorem~2 with $F=\\Q$": "定理~2，取 $F=\\Q$",
    "Theorems~12.5(3)--(4), 13.4(3) and Proposition~15.21": "定理~12.5(3)--(4)，13.4(3) 和命题~15.21",
    "Lemma~3.1 and Proposition~5.1": "引理~3.1 和命题~5.1",
    "Lemma~3.1": "引理~3.1",
    "Definition~4.1": "定义~4.1",
    "(5.4)": "(5.4)",
    "Lemma~23.6": "引理~23.6",
    "Main Theorem": "主定理",
    "Corollaries~3.59 and~4.22": "推论~3.59 和~4.22",
    "pp.~293--295": "第~293--295~页",
    "(5.4), (5.7.1)": "(5.4)，(5.7.1)",
    "Equations~(5.5.1), (8.12.1), (8.12.3), (8.12.4)": "式~(5.5.1)，(8.12.1)，(8.12.3)，(8.12.4)",
    "(5.3)": "(5.3)",
    "Equation~(13.7.1) and Section~13.12": "式~(13.7.1) 和第~13.12~节",
    "Sections~13.9--13.12": "第~13.9--13.12~节",
    "Theorem~12.5(1)": "定理~12.5(1)",
    "Theorems~6.6(1) and~9.7": "定理~6.6(1) 和~9.7",
    "Equation~(13.10.1)": "式~(13.10.1)",
    "Theorem~4.6, Sections~5.5, 5.7, 6.3, Lemma~13.10(1)": "定理~4.6，第~5.5、5.7、6.3~节，引理~13.10(1)",
    "Section~4.5": "第~4.5~节",
    "Equation~(13.12.4)": "式~(13.12.4)",
    "Lemma~7.19": "引理~7.19",
    "Theorem~13.5(2)": "定理~13.5(2)",
    "Theorem~12.5(1), p.~221": "定理~12.5(1)，第~221~页",
    "Theorem~9.7": "定理~9.7",
    "Sections~4.10, 6.3 and 9.2--9.4": "第~4.10、6.3 和~9.2--9.4~节",
    "Theorem~1, pp.~611--612": "定理~1，第~611--612~页",
    "Sections~15.7--15.8": "第~15.7--15.8~节",
    "Theorem~12.5(3),(4)": "定理~12.5(3),(4)",
    "Section~4.4, Theorem~3 and Corollary~2": "第~4.4~节，定理~3 和推论~2",
    "Theorem~13.6 and proof of Proposition~13.7, p.~227": "定理~13.6 和命题~13.7 的证明，第~227~页",
    "Sections~4.7, 5.5, 6.3": "第~4.7、5.5、6.3~节",
    "Example~13.3": "例~13.3",
    "Lemma~13.10(1)": "引理~13.10(1)",
    "Theorem~13.4(3)": "定理~13.4(3)",
    "Corollary~5.3": "推论~5.3",
    "Theorem~4.1 and Lemma~6": "定理~4.1 和引理~6",
    "(36)--(37) and Lemma~6": "(36)--(37) 和引理~6",
    "(17), p.~24": "(17)，第~24~页",
    "Lemma~3.7": "引理~3.7",
    "\\S1.1": "\\S1.1",
    "Theorem~15.2 and end of \\S15.6": "定理~15.2 和 \\S15.6 末尾",
    "\\S15.8, p.~256": "\\S15.8，第~256~页",
    "\\S\\S2--3, 6": "\\S\\S2--3，6",
    "(15.6.5)": "(15.6.5)",
    "(15.5.1)": "(15.5.1)",
    "pp.~258--259": "第~258--259~页",
    "\\S15.5": "\\S15.5",
    "p.~258": "第~258~页",
    "Proposition~1.3(1), (15.4.1)": "命题~1.3(1)，(15.4.1)",
    "Proposition~1.3(1)(ii), (15.4.1)": "命题~1.3(1)(ii)，(15.4.1)",
    "\\S15.3": "\\S15.3",
    "\\S4.2.3": "\\S4.2.3",
    "\\S4.1.1": "\\S4.1.1",
    "Corollary~14.2.14 and Theorem~16.1.4": "推论~14.2.14 和定理~16.1.4",
    "Theorem~IV.1.18": "定理~IV.1.18",
    "Section~84": "第~84~节",
    "Proposition~7.15": "命题~7.15",
    "Introduction, Theorem~A and (2)": "引言，定理~A 和 (2)",
    "Lemma~15.20": "引理~15.20",
    "Corollary~14.3(1)--(2)": "推论~14.3(1)--(2)",
    "p.~236": "第~236~页",
    "Theorem~5.3": "定理~5.3",
    "Sections~3.7--3.11": "第~3.7--3.11~节",
    "Section~3.6, p.~20": "第~3.6~节，第~20~页",
    "(3.5), p.~17": "(3.5)，第~17~页",
    "Lemma~4.1": "引理~4.1",
    "Proposition~3.1": "命题~3.1",
    "Chapter~I, Corollary~2.3": "第~I~章，推论~2.3",
    "Lemma~4.7": "引理~4.7",
    "Table~1, curve~32A2": "表~1，曲线 32A2",
    "Corollary~8.3, p.~343": "推论~8.3，第~343~页",
    "Section~1, (1.1)--(1.3)": "第~1~节，(1.1)--(1.3)",
    "Definition~2.1": "定义~2.1",
    "(4.6)": "(4.6)",
    "(2.7)": "(2.7)",
    "Section~89": "第~89~节",
    "Theorem~5.5": "定理~5.5",
    "Theorem~2": "定理~2",
    "Theorem~A and condition~(2) in the Introduction": "定理~A 和引言中的条件~(2)",
    "Theorem~1.2, p.~1": "定理~1.2，第~1~页",
    "Theorem~1.3, last sentence, p.~3": "定理~1.3 的末句，第~3~页",
    "pp.~62--63, Theorem~1.1": "第~62--63~页，定理~1.1",
    "Theorem~1.1(i)": "定理~1.1(i)",
    "Theorem~1.1(ii), p.~1": "定理~1.1(ii)，第~1~页",
    "pp.~722--724, Theorem~1.4": "第~722--724~页，定理~1.4",
    "Theorem~1.4": "定理~1.4",
    "p.~725": "第~725~页",
    "Corollary and Remark~1, p.~449": "推论和注~1，第~449~页",
    "Proposition~2 and Section~10": "命题~2 和第~10~节",
    "(86.1)": "(86.1)",
    "Section~91.1": "第~91.1~节",
    "Definition~6.1": "定义~6.1",
    "Proposition~91.5": "命题~91.5",
    "Sections~87.1 and~91.1": "第~87.1~节和第~91.1~节",
    "Theorem~92.2": "定理~92.2",
    "Section~1.1, Proposition~1.2.3 and Lemma~1.2.6": "第~1.1~节，命题~1.2.3 和引理~1.2.6",
    "Corollary~1.2": "推论~1.2",
    "Conjecture~1.2.8, Proposition~1.2.9(b) and Theorem~1.3.1": "猜想~1.2.8，命题~1.2.9(b) 和定理~1.3.1",
    "Remark~10": "注~10",
    "(2.4)": "(2.4)",
    "Corollary~14.3(2)": "推论~14.3(2)",
    "Corollary~92.3": "推论~92.3",
    "(92.4)": "(92.4)",
    "(92.3)": "(92.3)",
    "Lemma~83.6": "引理~83.6",
    "Section~15": "第~15~节",
    "Chapter~4, pp.~107--108, Tables~1 and~2, curve 389A1, and Table~4, class 389A": "第~4~章，第~107--108~页，表~1 和~2 中的曲线 389A1 及表~4 中的同源类 389A",
    "Equations~(3), (6)--(8) and Theorem~2.3(iv)": "式~(3)，(6)--(8) 和定理~2.3(iv)",
    "Corollary~85.2": "推论~85.2",
    "Section~89.2": "第~89.2~节",
    "Theorem~1.1 and Section~3(viii)": "定理~1.1 和第~3(viii)~节",
    "Introduction": "引言",
    "Theorems~3 and~4": "定理~3 和~4",
    "Theorem~(A) and Sections~0.5, 0.8": "定理~(A) 和第~0.5、0.8~节",
    "Equations~(2.8.5)--(2.8.6)": "式~(2.8.5)--(2.8.6)",
    "Section~3.4": "第~3.4~节",
    "Section~1.1": "第~1.1~节",
    "pp.~208--209": "第~208--209~页",
    "Corollary~2 to Theorem~4": "定理~4 的推论~2",
    "Proposition~II.1(ii)": "命题~II.1(ii)",
    "Theorem~12.3": "定理~12.3",
    "pp.~79--80": "第~79--80~页",
    "Theorem~1.3 and its proof": "定理~1.3 及其证明",
    "\\S II.1.2": "\\S II.1.2",
    "pp.~136, 138--139, (2)": "第~136、138--139~页，(2)",
    "Theorems~1 and~3": "定理~1 和~3",
    "p.~324": "第~324~页",
    "\\S8, step~6, pp.~49--50": "\\S8，第~6~步，第~49--50~页",
    "\\S8, step~7, p.~50": "\\S8，第~7~步，第~50~页",
    "Proposition~X.1.4": "命题~X.1.4",
    "Appendix, even case": "附录，偶数情形",
    "Theorem~7.3": "定理~7.3",
    "Theorem~2, with $F=\\Q$": "定理~2，取 $F=\\Q$",
    "Theorem~1.1.2(iii), \\S\\S7.2.5--7.4": "定理~1.1.2(iii)，\\S\\S7.2.5--7.4",
    "p.~407, before (48)": "第~407~页，(48) 之前",
    "Sections~4.1--4.3": "第~4.1--4.3~节",
    "Equation~(3.5)": "式~(3.5)",
    "Theorem~4.4 and (4.10)": "定理~4.4 和(4.10)",
    "(18)--(19)": "(18)--(19)",
    "(11)--(13)": "(11)--(13)",
    "(4)": "(4)",
    "Proposition~4, (8)--(10)": "命题~4，(8)--(10)",
    "Theorem~8.6": "定理~8.6",
    "Section~3.3 and Proposition~3.4, arXiv version~2": "第~3.3~节和命题~3.4，arXiv 第~2~版",
    "Proposition~3.2": "命题~3.2",
    "Proposition~3.2 and Lemma~3.3": "命题~3.2 和引理~3.3",
    "Section~8": "第~8~节",
    "Lemma~3.3": "引理~3.3",
    "proof of Lemma~8.1": "引理~8.1 的证明",
    "Section~8.1": "第~8.1~节",
    "Theorem~3 and correction": "定理~3 及勘误",
    "proof of Proposition~1, pp.~5--6": "命题~1 的证明，第~5--6~页",
    "Lemma~8.7, pp.~54--55": "引理~8.7，第~54--55~页",
    "Theorems~3 and~4, Corollary~1 and correction": "定理~3 和~4，推论~1 及勘误",
    "Corollaires~3.3.4--5": "推论~3.3.4--5",
    "main theorem, (ii) and (i)": "主定理第~(ii) 和 (i) 项",
    "p.~2": "第~2~页",
    "Corollary~2.5": "推论~2.5",
    "Theorem~2.4": "定理~2.4",
    "Section~10.2": "第~10.2~节",
    "Theorem~9.3": "定理~9.3",
    "Theorem~4": "定理~4",
    "Theorem~A and Corollary~B": "定理~A 和推论~B",
    "Propositions~3.1 and~3.4": "命题~3.1 和~3.4",
    "proof of Theorem~11.17, p.~976": "定理~11.17 的证明，第~976~页",
    "Sections~3.1--3.2": "第~3.1--3.2~节",
    "(3.7)": "(3.7)",
}

CITE = re.compile(r"\\cite\[([^]]+)\](?=\{)")
EVENT = re.compile(
    r"\\begin\{(equation\*?|align\*?|gather\*?|multline\*?|alignat\*?|tikzpicture|tabular\*?|longtable)\}.*?\\end\{\1\}"
    r"|\\\[.*?\\\]|(?<!\\)\$.*?(?<!\\)\$|\\\(.*?\\\)"
    r"|\\Crefrange\{[^{}]*\}\{[^{}]*\}|\\hyperref\[[^]]+\]"
    r"|\\(?:ref|Cref|cref|eqref|label|pageref|cite)\*?(?:\[[^]]*\])?\{[^{}]+\}"
    r"|\\(?:addtocounter|setcounter)\{[^{}]+\}\{[^{}]+\}"
    r"|\\(?:stepcounter|refstepcounter|begin|end)\{[^}]+\}"
    r"|\\(?:inConstruction|inComparison|inPeriods|ixpair|href|hypertarget)\{[^{}]*\}\{[^{}]*\}"
    r"|\\(?:ixpage|ixhead|getpagerefnumber)\{[^{}]*\}"
    r"|\\(?:ixsubterm|ixterm|ixparent|hypertarget|phantomsection|footnotemark|footnotetext)\b"
    r"|\\(?:part|section|subsection|subsubsection|paragraph|caption|tableofcontents|qed|item|footnote|par)\b",
    re.S,
)


def translate_markers(src):
    def locator(match):
        key = " ".join(match[1].split())
        if key not in LOCATORS:
            raise ValueError(f"Unreviewed reference locator in 0761: {key}")
        return r"\cite[" + LOCATORS[key] + "]"
    for en, zh in PREDICATES.items():
        src = src.replace(en, zh)
    return CITE.sub(locator, src)


def event_rows(src):
    """Compare all formula tokens in order with the surrounding references and counters."""
    return [[tuple(re.findall(r"\\[A-Za-z]+|\\.|[^\s]", m[0])) for m in EVENT.finditer(block)]
            for block in re.split(r"\n\s*\n", src.strip())]


HEADING_SPACE = r"""\newcommand{\ReserveHeading}[1]{
  \ifdim#1>24\baselineskip
    \Needspace{24\baselineskip}
  \else
    \Needspace{#1}
  \fi}"""


def check_heading_space(header):
    """Only the 30-line reservation for section 20.3 exceeds the Chinese cap."""
    if header.count(HEADING_SPACE) != 1:
        raise ValueError("0761 heading space definition changed")
    return header.replace(HEADING_SPACE, "")


def prepare(pa, a, pb, b):
    # Only seven statement classes are defined. The English hook also
    # lists six unused class names in its reusable AMS template.
    statement_aliases(pb)
    roster = (r"\forcsvlist{\reservehead}{theorem,lemma,proposition,corollary,claim,"
              r"definition,convention,construction,notation,assumption,example,remark,hypothesis}")
    if pa.count(roster) != 1:
        raise ValueError("0761 English statement classes changed")
    title = r"\title[The strong Birch and Swinnerton-Dyer conjecture for elliptic curves over $\Q$]"
    if pa.count(title + "\n{") != 1:
        raise ValueError("0761 English title changed")
    pa = pa.replace(title + "\n{", title + "{")
    for en, zh in COMPANIONS.items():
        if pa.count(en) != 1 or pb.count(zh) != 1:
            raise ValueError("Companion URL or named destination rule changed")
        pa = pa.replace(en, zh)
    for header in pa, pb:
        if header.count(r"\date{}") != 1 or header.count(r"\author{OpenAI}") != 1:
            raise ValueError("0761 author or empty date changed")
    if r"\title{有理数域 $\Q$ 上椭圆曲线的强\\Birch–Swinnerton-Dyer 猜想}" not in pb:
        raise ValueError("0761 title changed")
    pb = check_heading_space(pb)
    # The field shorthands are declared before theorem styles in ctexart.
    # Check their complete definitions before comparing declaration order.
    fields = "\n".join(r"\newcommand{\%s}{\mathbb %s}" % (c, c) for c in "QRCZ")
    operators = r"\DeclareMathOperator{\Reg}{Reg}"
    if any(header.count(fields) != 1 or header.count(operators) != 1 for header in (pa, pb)):
        raise ValueError("0761 field or operator definition changed")
    pb = pb.replace(fields, "").replace(operators, fields + "\n" + operators)
    for m in (r"\\Declare(?:MathSymbol|SymbolFont|FontShape|FontFamily).*\{(?:shasymbols|shacyr)\}.*",
              r"\\DeclareMathSymbol\{\\Sha\}.*", r"\\SetSymbolFont\{shasymbols\}.*"):
        if re.findall(m, pa) != re.findall(m, pb):
            raise ValueError("0761 Sha declaration changed")
    for declaration in (
            r"\newcommand{\zhrefname}[2]{\crefname{#1}{#2}{#2}\Crefname{#1}{#2}{#2}}",
            "\\newcommand{\\reservehead}[1]{\n  \\AtBeginEnvironment{#1}{\\crefalias{theorem}{#1}}\n  \\BeforeBeginEnvironment{#1}{\\Needspace{3.5\\baselineskip}}}"):
        if pb.count(declaration) != 1:
            raise ValueError("0761 Chinese reference / page layout macro changed")
        pb = pb.replace(declaration, "")
    for item in (
            r"\newcommand{\partnumberbox}[1]{\makebox[5.6em][l]{#1}}",
            r"\newcommand{\sectionnumberbox}[1]{\makebox[2.3em][r]{#1}}",
            r"\newcommand{\tocreferences}{\def\l@section{\@tocline{1}{7pt}{0pt}{}{}}}"):
        if pa.count(item) != 1 or item in pb:
            raise ValueError("0761 English table of contents changed")
        pa = pa.replace(item, "")
    reserve = ("\\newcommand{\\reservehead}[1]{\n"
               "  \\AtBeginEnvironment{#1}{\\crefalias{theorem}{#1}}\n"
               "  \\BeforeBeginEnvironment{#1}{\\ReserveHeading{3.5\\baselineskip}}}")
    if pa.count(reserve) != 1:
        raise ValueError("0761 English theorem heading macro changed")
    pa = pa.replace(reserve, "")
    for header in pa, pb:
        if header.count(r"\renewcommand{\thepart}{\Roman{part}}") != 1:
            raise ValueError("0761 part counter changed")
    if a.count(WRAPPER) != 1 or b.count(r"\maketitle") != 1:
        raise ValueError("0761 title wrapper changed")
    a = a.replace(WRAPPER, "").replace(
        "\\pdfbookmark[1]{Title and abstract}{cover}\n",
        "\\pdfbookmark[1]{题名与摘要}{cover}\n\\maketitle\n")
    a = a.replace(r"\pdfbookmark[1]{Contents}{contentsmark}", r"\pdfbookmark[1]{目录}{contentsmark}")
    if not all(b.count(x) == 1 for x in (r"\pdfbookmark[1]{目录}{contentsmark}",
                                          r"\pdfbookmark[1]{题名与摘要}{cover}",
                                          r"\section{引言}\label{intro}")):
        raise ValueError("0761 front matter changed")
    for en, zh in (("Companion papers", "配套论文"), ("Other references", "其他参考文献")):
        if b.count(r"\textit{" + zh + "}") != 1:
            raise ValueError("0761 bibliography heading changed")
        a = a.replace(r"\textit{" + en + "}", r"\textit{" + zh + "}")
    begin = r"\begin{thebibliography}"
    running = "\\markboth{记号与术语索引}{记号与术语索引}\n"
    guard = "\\par}\n\\nopagebreak[4]\n译名《"
    if b.count(running) != 1 or b.count(guard) != 16:
        raise ValueError("0761 index header or bibliography page break changed")
    b = b.replace(running, "").replace(guard, "\\par}\n译名《")
    index = r"\label{index:terms}"
    for marker, title, prefix in ((index, "记号与术语索引", False), (begin, "参考文献", True)):
        command = r"\addcontentsline{toc}{section}{" + title + "}"
        pair = command + "\n" + marker if prefix else marker + "\n" + command
        if b.count(pair) != 1 or b.count(command) != 1:
            raise ValueError("0761 contents target missing: " + title)
        b = b.replace(pair, marker)
    layout = (r"\setlength{\baselineskip}{10.6pt}" + "\n"
              r"\setlength{\smallskipamount}{1.8pt}")
    if b.count(layout) != 1:
        raise ValueError("0761 index spacing changed")
    b = b.replace(layout, r"\setlength{\baselineskip}{12.3pt}")
    # A standalone \noindent followed by a blank line inserts a spurious
    # empty paragraph. Keep the skip, attach the indent rule to the text.
    english = "\\smallskip\\noindent\n\nWrite the legs as"
    chinese = "\\smallskip\n\n\\noindent 将两条直角边的长写成"
    if a.count(english) != 1 or b.count(chinese) != 1:
        raise ValueError("0761 post-triangle paragraph changed")
    a = a.replace(english, "\\smallskip\n\n\\noindent Write the legs as")
    b = b.replace("\\phantomsection\\label{elliptic:end}\n\\clearpage",
                  "\\phantomsection\\label{elliptic:end}\\clearpage")
    a = translate_markers(a)
    if figure_tokens(a) != figure_tokens(b):
        raise ValueError("0761 TikZ token mismatch")
    left, right = (s.split(begin, 1)[0] for s in (a, b))
    check_index(left, right)
    ea, eb = map(event_rows, (left, right))
    if ea != eb:
        i = next((i for i, (x, y) in enumerate(zip(ea, eb), 1) if x != y),
                 min(len(ea), len(eb)) + 1)
        raise ValueError(f"0761 event mismatch in paragraph {i}")
    # The #1 of \hyperref inside \ixpage is a formal parameter, not a
    # document label. Check the definition and every actual target before
    # excluding just the macro definition from the generic reference scan.
    page = r"\newcommand{\ixpage}[1]{\hyperref[#1]{\pageref*{#1}}}"
    for source in (left, right):
        if source.count(page) != 1:
            raise ValueError("0761 index link macro changed")
        index_targets(source)
    a, b = (s.replace(page, r"\newcommand{\ixpage}[1]{}") for s in (a, b))
    b = verify_titles(a, b)
    return pa, a, pb, b


def index_targets(src):
    index = src.split(r"\begin{multicols}")[-1].split(r"\end{multicols}")[0]
    labels = set(re.findall(r"\\label\{([^}]+)\}", src))
    pages = re.findall(r"\\ixpage\{([^}]+)\}", index)
    pairs = re.findall(r"\\ixpair\{([^}]+)\}\{([^}]+)\}", index)
    targets = set(pages) | {k for pair in pairs for k in pair}
    if len(pages) != 75 or len(pairs) != 36 or not targets <= labels:
        raise ValueError("0761 missing index page, pair or referenced label")
    return targets


def verify_titles(a, b):
    """Keep original bibliography and check both titles in compound entries."""
    pattern = r"(?m)^\\bibitem(?:\[[^]]*\])?\{([^}]+)\}"
    def refs(src):
        return re.split(pattern, src.split(r"\begin{thebibliography}")[1])[1:]
    en, zh = refs(a), refs(b)
    if len(en) != 236 or en[::2] != zh[::2]:
        raise ValueError("0761 bibliography keys changed")
    line = re.compile(r"(?m)^译名《([^》\n]+)》。(?:(载于|另见)《([^》\n]+)》。)?([^\n]*)$")
    def math(src):
        return [re.findall(r"\\[A-Za-z]+|\\.|[^\s]", m[0])
                for m in re.finditer(r"(?<!\\)\$.*?(?<!\\)\$|\\\(.*?\\\)", src, re.S)]
    for key, x, y in zip(en[::2], en[1::2], zh[1::2]):
        found = line.findall(y)
        if len(found) != 1 or line.sub("", y).split() != x.split():
            raise ValueError("0761 original bibliography altered: " + key)
        title, conjunction, work, note = found[0]
        kind = "载于" if x.count(r"\emph{") == 2 else ""
        if (kind != conjunction or not re.search(r"[\u4e00-\u9fff]", title)
                or (kind and not re.search(r"[\u4e00-\u9fff]", work))
                or math(title + " " + work) != math(x) or re.search(r"[\\$]", note)):
            raise ValueError("0761 Chinese title or title math changed: " + key)
    # The shared checker expects just the first title on its own line.
    return line.sub(lambda m: "译名《" + m[1] + "》。", b)
