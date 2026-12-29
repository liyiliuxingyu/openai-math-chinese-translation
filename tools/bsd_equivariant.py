"""Structural checks for the 25 December edition of paper 0764."""
import re

from artin_interpolation import WRAPPER

COMPANIONS = {
    "\\newcommand{\\inArtin}[2]{\\href{../Artin-holomorphy-and-positive-interpolation-December-25-2026/paper.pdf\\##1.#2}{#2}}": "\\newcommand{\\inArtin}[2]{\\href{https://raw.githubusercontent.com/openai/math/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Artin-holomorphy-and-positive-interpolation-December-25-2026/paper.pdf\\#nameddest=#1.#2}{#2}}",
    "\\newcommand{\\inPeriods}[2]{\\href{../Synthetic-arithmetic-cohomology-III-Periods-heights-and-regulators-December-25-2026/paper.pdf\\##1.#2}{#2}}": "\\newcommand{\\inPeriods}[2]{\\href{https://raw.githubusercontent.com/openai/math/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-III-Periods-heights-and-regulators-December-25-2026/paper.pdf\\#nameddest=#1.#2}{#2}}",
    "\\newcommand{\\inElliptic}[2]{\\href{../The-strong-Birch-and-Swinnerton-Dyer-conjecture-for-elliptic-curves-over-Q-December-25-2026/paper.pdf\\##1.#2}{#2}}": "\\newcommand{\\inElliptic}[2]{\\href{https://raw.githubusercontent.com/openai/math/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-strong-Birch-and-Swinnerton-Dyer-conjecture-for-elliptic-curves-over-Q-December-25-2026/paper.pdf\\#nameddest=#1.#2}{#2}}",
    "\\newcommand{\\inBSD}[2]{\\href{../The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/paper.pdf\\##1.#2}{#2}}": "\\newcommand{\\inBSD}[2]{\\href{https://raw.githubusercontent.com/openai/math/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/paper.pdf\\#nameddest=#1.#2}{#2}}",
}

PREDICATES = {
    "\\begin{tabular}{@{}p{.34\\linewidth}@{\\hspace{.02\\linewidth}}p{.64\\linewidth}@{}}\n\\multicolumn{2}{@{}l}{\\color{black}\\bfseries\nOrders, divisibility and nonvanishing}\\\\\n\\midrule\n\\claim{One Artin component}\n  {\\Cref{th:component,cor:projected-leading}}\n{We determine the order and leading modulus on endomorphism\n   summands. For the phase we give an analytic expression~\\eqref{eq:component-phase}.\n   A general arithmetic formula remains open.}\n\\claim{Divisibility of central values}\n  {\\Cref{sp:density:law}}\n{In the elliptic case equality in the valuation bound is\n   equivalent to generation modulo $\\ell$ in the reduction\n   of Bloch's extension. In higher dimension the bound\n   concerns a product over characters.}\n\\claim{Simultaneous nonvanishing}\n  {\\Cref{sp:density:simultaneous}}\n  {For a finite list of abelian varieties and each sufficiently large\n   $\\ell$, we find primes $q\\equiv1\\bmod\\ell$ where adjoining the $\\ell$-power\n   subfields of $\\Q(\\zeta_q)$ adds no points. Each nontrivial character\n   then gives central order zero.}\n\\addlinespace[.5em]\n\\multicolumn{2}{@{}l}{\\color{black}\\bfseries\nCoefficients and arithmetic applications}\\\\\n\\midrule\n\\claim{Exact coefficients}\n  {\\Cref{th:twist,th:quintic}}\n{For $e=1$ and rational-valued characters the coefficient is positive.\n   In the quintic example we determine the phases of all four\n   derivatives as well.}\n\\claim{Trace equations}\n  {\\Cref{th:quintic-sha,ex:contact-five}}\n  {Two trace equations construct eighty classes. The residue $9\\bmod11$\n   detects the Brauer--Manin obstruction for the fiber over $(13,33)$.}\n\\claim{Summands of $\\Sha$}\n  {\\Cref{cor:trace-summand,cor:prescribed-primary-sha}}\n  {Any finite abelian group $D$ occurs as a summand split by a prescribed\n   cyclic field of degree $\\exp D$. To prescribe an entire $p$-primary\n   group we choose the field as well.}\n\\claim{Kato's main conjecture}\n  {\\Cref{cyclotomic:main}}\n{Away from two, first cohomology modulo Kato's zeta\n   classes has the same length as second cohomology at\n   each height-one prime.}\n\\claim{Point counts and residues}\n  {\\Cref{th:count-product,thm:13-gaussian}}\n{Two counts per place separate the contribution of prime\n   squares from the leading coefficient. The covariance of\n   residue sums recovers ranks of homomorphism groups.}\n\\claim{Recovering the ground field}\n  {\\Cref{th:cubic-recovery}}\n  {Among triples satisfying the stated local conditions, the Euler\n   product after cubic base change determines the embedded ground\n   field and the variety up to isogeny over it.}\n\\claim{The integral point lattice}\n  {\\Cref{th:quintic-surface,th:explicit-coefficient}}\n  {In degree $n$ of our multiquadratic tower the Jacobian has rank $n$.\n   Treating the twist generators as a basis would overestimate the\n   regulator by a factor of $n^n$.}\n\\end{tabular}": "\\begin{tabular}{@{}p{.34\\linewidth}@{\\hspace{.02\\linewidth}}p{.64\\linewidth}@{}}\n\\multicolumn{2}{@{}l}{\\color{black}\\bfseries\n阶、整除性与非消失性}\\\\\n\\midrule\n\\claim{单个 Artin 分量}\n  {\\Cref{th:component,cor:projected-leading}}\n  {确定自同态直和分量上的阶与首项系数的模。对于相位，我们给出解析表达式~\\eqref{eq:component-phase}。一般的算术公式仍有待解决。}\n\\claim{中心值的整除性}\n  {\\Cref{sp:density:law}}\n  {在椭圆曲线情形下，赋值界取等号等价于在 Bloch 扩张的约化中模 $\\ell$ 的生成性。在高维情形下，此界涉及对诸特征标取的乘积。}\n\\claim{同时非消失}\n  {\\Cref{sp:density:simultaneous}}\n  {对有限多个阿贝尔簇和每个充分大的 $\\ell$，我们找到素数 $q\\equiv1\\bmod\\ell$，使得添入次数为 $\\ell$ 的幂的 $\\Q(\\zeta_q)$ 的各子域后不增加点。此时每个非平凡特征标对应的中心点处的阶均为零。}\n\\addlinespace[.5em]\n\\multicolumn{2}{@{}l}{\\color{black}\\bfseries\n系数及算术应用}\\\\\n\\midrule\n\\claim{系数的确切值}\n  {\\Cref{th:twist,th:quintic}}\n  {对于 $e=1$ 和取有理值的特征标，系数为正。在五次扩张的例子中，我们还确定了全部四个导数的相位。}\n\\claim{迹方程}\n  {\\Cref{th:quintic-sha,ex:contact-five}}\n  {由两个迹方程构造八十个类。用剩余类 $9\\bmod11$ 可检测出 $(13,33)$ 上方纤维的 Brauer--Manin 障碍。}\n\\claim{$\\Sha$ 的直和项}\n  {\\Cref{cor:trace-summand,cor:prescribed-primary-sha}}\n  {任意有限阿贝尔群 $D$ 都可作为直和项出现，并在预先指定的次数为 $\\exp D$ 的循环数域上分裂。为指定整个 $p$ 准素群，数域也由我们选取。}\n\\claim{Kato 主猜想}\n  {\\Cref{cyclotomic:main}}\n  {在每个不含二的高度一素理想处，一次上同调模去 Kato 的 zeta 类所得的商与二次上同调具有相同的长度。}\n\\claim{点数与留数}\n  {\\Cref{th:count-product,thm:13-gaussian}}\n  {每个素位的两个点数将素数平方的贡献与首项系数分离。留数和的协方差恢复同态群的秩。}\n\\claim{恢复基域}\n  {\\Cref{th:cubic-recovery}}\n  {在满足所述局部条件的三元组中，三次基变换后的 Euler 乘积确定带嵌入的基域以及该域上簇的同源类。}\n\\claim{整点格}\n  {\\Cref{th:quintic-surface,th:explicit-coefficient}}\n  {在所考察的多二次扩张塔中，次数为 $n$ 的一层上 Jacobian 簇的秩为 $n$。若把各扭曲的生成元当作一组基，调节子的计算值会是真值的 $n^n$ 倍。}\n\\end{tabular}",
    "\\text{as $\\Z[\\zeta]$-modules}": "\\text{作为 $\\Z[\\zeta]$ 模}",
    "(\\Cref{th:explicit-coefficient}).": "(\\text{\\Cref{th:explicit-coefficient}}).",
    "{\\rm good}": "\\text{为好素数}",
    "{Exponential lattice}": "{指数格}",
    "{Néron Lie lattice}": "{Néron 模型的 Lie 格}",
    "\\text{for each } \\mathcal O": "\\text{对每个 } \\mathcal O",
    "\\quad\\text{in }L^1_{\\rm loc}(\\C).": "\\quad\\text{在 }L^1_{\\rm loc}(\\C)\\text{ 中}.",
    "\\quad\\text{on }W\\otimes\\mathcal O_E": "\\quad\\text{作用于 }W\\otimes\\mathcal O_E",
    "\\quad\\text{for all }a\\in": "\\quad\\text{对所有 }a\\in",
    "\\quad\\text{in }\\mathbf R/\\pi\\Q,": "\\quad\\text{在 }\\mathbf R/\\pi\\Q\\text{ 中},",
    "\\text{weighted sum}": "\\text{加权和}",
    "\\quad\\text{in }\\Z_p[[X]],": "\\quad\\text{在 }\\Z_p[[X]]\\text{ 中},",
    "\\text{row sums}": "\\text{行和}",
    "\\text{column sums}": "\\text{列和}",
    "{Over $H_{11}$}": "{在 $H_{11}$ 上}",
    "{Over $\\mathbf F_{11}$}": "{在 $\\mathbf F_{11}$ 上}",
    "\\text{odd and prime to }C": "\\text{为奇数且与 }C\\text{ 互素}",
    "\\text{real logarithmic norms}": "\\text{实对数范数}",
    "\\text{reduction modulo }q": "\\text{模 }q\\text{ 约化}",
    "\\text{height matrix}": "\\text{高度矩阵}",
    "\\text{points in }J(\\mathbf F_q)\\otimes\\Z_\\ell": "J(\\mathbf F_q)\\otimes\\Z_\\ell\\text{ 中的点}",
    "\\text{Condition for valuation one}": "\\text{赋值为一的条件}",
    "\\text{Proportion passing}": "\\text{通过检验的比例}",
    "\\text{never}": "\\text{不可能}",
    "\\text{lengths}": "\\text{长度}",
    "\\text{limit}": "\\text{极限}",
    "\\text{all}": "\\text{合计}",
    "\\text{curve}": "\\text{曲线}",
    "\\text{overall}": "\\text{总体}",
    "\\text{original curve}": "\\text{原曲线}",
    "{possible cancellation}": "{可能相消}",
    "{all Tate powers}": "{所有 Tate 幂}",
    "{finite characters}": "{有限阶特征标}",
    "node[right,black] {Curve};": "node[right,black] {曲线};",
    "node[right,black] {Curve $+\\,2\\log 2$};": "node[right,black] {曲线 $+\\,2\\log 2$};",
    "node[right,black] {Jacobian};": "node[right,black] {Jacobian 簇};",
    "\\text{ prime}": "\\text{ 为素数}",
    "\\text{error}": "\\text{误差}",
    "\\text{ arbitrary locations}": "\\text{ 任意位置}",
    "\\text{total variation}": "\\text{总变差}",
    "\\text{bounded-Lipschitz}": "\\text{有界 Lipschitz 半范数}",
    "\\text{allowance}": "\\text{容许量}",
    "\\qquad\\text{or}\\qquad": "\\qquad\\text{或}\\qquad",
    "{above $\\mathrm{id}_K$}": "{$\\mathrm{id}_K$ 上方}",
    "{above $\\sigma$}": "{$\\sigma$ 上方}",
    "\\quad\\text{over }\\overline\\Q_q": "\\quad\\text{在 }\\overline\\Q_q\\text{ 上}",
    "\\quad\\text{is invertible}": "\\quad\\text{可逆}",
    "\\text{One complex twist or the trace kernel}": "\\text{单个复特征标扭曲或迹核}",
    "\\text{Full base change}": "\\text{完整的基变换}",
    "\\text{Identification}": "\\text{识别}",
    "\\text{Direct distance reading}": "\\text{直接读出距离}",
    "\\text{Random coordinate}": "\\text{随机坐标}",
    "\\text{Real traces}": "\\text{实值迹}",
    "\\text{ finite}": "\\text{ 为有限素位}",
    "\\text{source of the class}": "\\text{类的来源}",
    "\\text{global unit}": "\\text{整体单位}",
    "\\text{ split}": "\\text{ 分裂}",
    "\\text{ on the list}": "\\text{ 在表中}",
    "\\text{ for all }g\\in G": "\\text{ 对所有 }g\\in G\\text{ 成立}",
    "\\text{global unit and class of }P": "\\text{整体单位及 }P\\text{ 的类}",
    "\\text{class of a local point }W": "\\text{局部点 }W\\text{ 的类}",
    "{\\rm finite}": "\\text{有限}",
    "\\text{bounds for }h(T)": "h(T)\\text{ 的界}",
    "\\href{https://github.com/AndrewVSutherland/g2c-data/blob/master/gce_1000000_lmfdb.txt}{March 2016 dataset}": "\\href{https://github.com/AndrewVSutherland/g2c-data/blob/master/gce_1000000_lmfdb.txt}{2016 年 3 月数据集}",
    "\\href{https://github.com/AndrewVSutherland/g2c-data/blob/master/loadcurves.py\\#L146-L161}{loader}": "\\href{https://github.com/AndrewVSutherland/g2c-data/blob/master/loadcurves.py\\#L146-L161}{加载程序}",
    "\\href{https://github.com/AndrewVSutherland/g2c-data/blob/master/loadcurves.py\\#L294-L309}{numbering within each class and discriminant}": "\\href{https://github.com/AndrewVSutherland/g2c-data/blob/master/loadcurves.py\\#L294-L309}{在每个同源类和判别式下的编号规则}",
    "\\href{https://webusers.imj-prg.fr/~jean-loup.waldspurger/errata03112009.pdf}{Waldspurger's erratum of 3 November 2009, Section~1}": "\\href{https://webusers.imj-prg.fr/~jean-loup.waldspurger/errata03112009.pdf}{Waldspurger 于 2009 年 11 月 3 日所作勘误的第~1~节}",
}

LOCATORS = {
    "Conjecture~1.1": "猜想~1.1",
    "Section~13.1, Theorems~29(b) and~30": "第~13.1~节，定理~29(b) 和~30",
    "Sections~\\inElliptic{section}{20}--\\inElliptic{section}{22}, Lemma~\\inElliptic{theorem}{20.1} and Corollary~\\inElliptic{theorem}{22.3}": "第~\\inElliptic{section}{20}--\\inElliptic{section}{22}~节，引理~\\inElliptic{theorem}{20.1} 和推论~\\inElliptic{theorem}{22.3}",
    "Section~2.2, Proposition~2.4": "第~2.2~节，命题~2.4",
    "Theorem~\\inBSD{theorem}{1.1}": "定理~\\inBSD{theorem}{1.1}",
    "Section~\\inArtin{section}{1}": "第~\\inArtin{section}{1}~节",
    "Theorem~\\inBSD{theorem}{9.2}": "定理~\\inBSD{theorem}{9.2}",
    "Conjecture~3.3": "猜想~3.3",
    "Conjecture~1 and Notation~15": "猜想~1 和记号~15",
    "Chapter~I, Theorem~(6.3)": "第~I~章，定理~(6.3)",
    "Corollary~14.3": "推论~14.3",
    "Theorem~A": "定理~A",
    "Theorem~1.2": "定理~1.2",
    "p.~420": "第~420~页",
    "Theorem~1.1": "定理~1.1",
    "Section~2, p.~422": "第~2~节，第~422~页",
    "Theorem~1": "定理~1",
    "Conjecture~4": "猜想~4",
    "Sections~4--5": "第~4--5~节",
    "Section~1": "第~1~节",
    "Section~\\inPeriods{section}{2}": "第~\\inPeriods{section}{2}~节",
    "Conjecture~1.1.1": "猜想~1.1.1",
    "Theorem~17.4": "定理~17.4",
    "Theorem~1.1.2": "定理~1.1.2",
    "Conjecture~12.10": "猜想~12.10",
    "Theorem~\\inElliptic{theorem}{19.2}": "定理~\\inElliptic{theorem}{19.2}",
    "Section~1, (1.2)": "第~1~节，(1.2)",
    "p.~417": "第~417~页",
    "Theorems~1.9 and~1.17": "定理~1.9 和~1.17",
    "Theorem~4.2": "定理~4.2",
    "Definition~\\inElliptic{theorem}{23.1} and Theorem~\\inElliptic{theorem}{23.2}": "定义~\\inElliptic{theorem}{23.1} 和定理~\\inElliptic{theorem}{23.2}",
    "Theorems~G and~H": "定理~G 和~H",
    "Equation~(1.1)": "式~(1.1)",
    "Theorem~1.3": "定理~1.3",
    "Definition~1.1": "定义~1.1",
    "Theorems~1.4--1.5 and Sections~32.1--32.3": "定理~1.4--1.5 和第~32.1--32.3~节",
    "Sections~1.2 and~6.2": "第~1.2~节和第~6.2~节",
    "Section~6.1": "第~6.1~节",
    "Equation~(1.7) and Theorem~1.2": "式~(1.7) 和定理~1.2",
    "Proposition~6.8(2)": "命题~6.8(2)",
    "Theorem~1.5": "定理~1.5",
    "Theorems~1.9 and 1.17": "定理~1.9 和~1.17",
    "Definition~2.3": "定义~2.3",
    "Section~32.1": "第~32.1~节",
    "Sections~32.1 and~32.3": "第~32.1~节和第~32.3~节",
    "Corollary~32.5": "推论~32.5",
    "Theorem~1.4 and Corollary~11.3": "定理~1.4 和推论~11.3",
    "Theorem~32.4": "定理~32.4",
    "Theorem~1.6 and Equation~(42.7)": "定理~1.6 和式~(42.7)",
    "Theorem~41.4": "定理~41.4",
    "Corollary~1.1": "推论~1.1",
    "Theorem~4 in arXiv:0810.2292v4": "arXiv:0810.2292v4 的定理~4",
    "Theorem~9.7": "定理~9.7",
    "Section~2.1": "第~2.1~节",
    "Section~1(f), Proposition~5 and its corollary, pp.~181--182": "第~1(f)~节，命题~5 及其推论，第~181--182~页",
    "Section~1(a) and proof of Theorem~1": "第~1(a)~节和定理~1 的证明",
    "Lemma~3.3": "引理~3.3",
    "Proposition~3 and following remark": "命题~3 及其后的注",
    "correction to Remark~2": "对注~2 的更正",
    "Section~5.1": "第~5.1~节",
    "Section~7.4, proof of Theorem~5": "第~7.4~节，定理~5 的证明",
    "Corollary~3.1": "推论~3.1",
    "Proposition~1.4": "命题~1.4",
    "Section~2": "第~2~节",
    "Proposition~1.6(i)": "命题~1.6(i)",
    "Lemma~2.6": "引理~2.6",
    "Section~1.6": "第~1.6~节",
    "Corollary~4.2": "推论~4.2",
    "Theorem~29.5": "定理~29.5",
    "Section~22": "第~22~节",
    "Equation~(3.7.1)": "式~(3.7.1)",
    "Example~VIII.8.5": "例~VIII.8.5",
    "Section~21.2": "第~21.2~节",
    "Theorem~2.5": "定理~2.5",
    "Theorem~3.3, Theorem~3.2 of the preprint": "定理~3.3，预印本中的定理~3.2",
    "Section~2.4 of the arXiv version": "arXiv 版第~2.4~节",
    "Chapter~III": "第~III~章",
    "Theorem~1.2.1 and Remark~3.1.2": "定理~1.2.1 和注~3.1.2",
    "Section~13.1": "第~13.1~节",
    "Theorem~2.3": "定理~2.3",
    "before Theorem~2.3": "定理~2.3 之前",
    "Remark~10": "注~10",
    "Section~2, Proposition~6(b)": "第~2~节，命题~6(b)",
    "Theorem~2.2(iii)": "定理~2.2(iii)",
    "Example~2.3 and Theorem~2.5(i)": "例~2.3 和定理~2.5(i)",
    "Section~9.3, Theorem~9.8": "第~9.3~节，定理~9.8",
    "proof of Proposition~2.1": "命题~2.1 的证明",
    "Proposition~3.3.5 and Theorem~3.4.1": "命题~3.3.5 和定理~3.4.1",
    "Corollary~20.2": "推论~20.2",
    "Remark~3.4": "注~3.4",
    "Section~1, (1.1)--(1.3)": "第~1~节，(1.1)--(1.3)",
    "Conjecture~2.7(ii) and the following sentence, p.~323": "猜想~2.7(ii) 及其后一句，第~323~页",
    "p.~1 of the author's version": "作者版第~1~页",
    "Theorem~2.1": "定理~2.1",
    "Theorems~3 and~4": "定理~3 和~4",
    "(29)": "(29)",
    "Remark~3.5": "注~3.5",
    "preprint v3, pp.~28--31": "预印本第~3~版，第~28--31~页",
    "Section~2.5.2": "第~2.5.2~节",
    "(26), (30)--(31)": "(26)，(30)--(31)",
    "(34)--(35)": "(34)--(35)",
    "Remark~3.8": "注~3.8",
    "Proposition~86.4": "命题~86.4",
    "Theorem~26.5 and Proposition~87.1": "定理~26.5 和命题~87.1",
    "Section~6.2": "第~6.2~节",
    "Theorem~40.5": "定理~40.5",
    "Theorem~24.2(1)": "定理~24.2(1)",
    "Theorems~34.5 and~50.2": "定理~34.5 和~50.2",
    "Lemma~78.2 and Theorem~78.6": "引理~78.2 和定理~78.6",
    "Section~86": "第~86~节",
    "Section~48": "第~48~节",
    "Theorem~48.4": "定理~48.4",
    "Definition~48.1 and Theorem~50.2": "定义~48.1 和定理~50.2",
    "Theorems~48.4 and~78.6": "定理~48.4 和~78.6",
    "Theorem~88.2": "定理~88.2",
    "Sections~65--66": "第~65--66~节",
    "Sections~2.1 and~4.1": "第~2.1~节和第~4.1~节",
    "Definition~58.5": "定义~58.5",
    "Lemma~66.4": "引理~66.4",
    "Sections~60 and~66": "第~60~节和第~66~节",
    "Section~60.1": "第~60.1~节",
    "Section~66.2": "第~66.2~节",
    "Theorem~66.5": "定理~66.5",
    "Lemma~4.4": "引理~4.4",
    "Proposition~2.4": "命题~2.4",
    "Lemma~66.1": "引理~66.1",
    "Definition~58.8": "定义~58.8",
    "Proposition~58.9": "命题~58.9",
    "Section~77": "第~77~节",
    "Section~37": "第~37~节",
    "Theorem~65.2": "定理~65.2",
    "Theorem~77.8": "定理~77.8",
    "Theorem~78.6": "定理~78.6",
    "Corollary~10.6": "推论~10.6",
    "Lemma~88.3": "引理~88.3",
    "Theorem~37.2": "定理~37.2",
    "Corollary~37.4 and Theorem~38.1": "推论~37.4 和定理~38.1",
    "Proposition~86.2": "命题~86.2",
    "Lemmas~77.4 and~77.6": "引理~77.4 和~77.6",
    "Lemma~77.4": "引理~77.4",
    "Equation~(77.1)": "式~(77.1)",
    "Lemma~77.6": "引理~77.6",
    "Lemma~55.3(3)": "引理~55.3(3)",
    "Lemma~62.8": "引理~62.8",
    "Proposition~10.8": "命题~10.8",
    "Lemma~9.8": "引理~9.8",
    "Lemma~9.5": "引理~9.5",
    "Proposition~10.2": "命题~10.2",
    "Lemma~10.1": "引理~10.1",
    "Proposition~10.3": "命题~10.3",
    "Corollary~10.5": "推论~10.5",
    "Theorem~67.1": "定理~67.1",
    "Proposition~7.3": "命题~7.3",
    "Theorem~11.2": "定理~11.2",
    "Theorem~22.2": "定理~22.2",
    "Sections~19.1 and~20.1": "第~19.1~节和第~20.1~节",
    "Lemma~25.2": "引理~25.2",
    "Theorem~22.2(1),(2)": "定理~22.2(1),(2)",
    "Corollary~20.12": "推论~20.12",
    "Equation~(20.1)": "式~(20.1)",
    "Section~20.2": "第~20.2~节",
    "Theorem~24.1": "定理~24.1",
    "Theorem~59.1": "定理~59.1",
    "Lemma~25.3": "引理~25.3",
    "Theorem~60.11": "定理~60.11",
    "Proposition~25.4": "命题~25.4",
    "Theorem~58.4": "定理~58.4",
    "Theorem~9.2": "定理~9.2",
    "Definition~2.5 and Proposition~2.6": "定义~2.5 和命题~2.6",
    "Proposition~3.1": "命题~3.1",
    "Theorem~38.1": "定理~38.1",
    "Section~2, pp.~44--45": "第~2~节，第~44--45~页",
    "Section~7.4(a),(b), p.~334": "第~7.4~节~(a)、(b)，第~334~页",
    "Theorem~3": "定理~3",
    "Theorem~(A) and Sections~0.4, 0.5, 0.8": "定理~(A) 和第~0.4、0.5、0.8~节",
    "Conjecture~2.7(ii)": "猜想~2.7(ii)",
    "Section~7.4, pp.~334--335": "第~7.4~节，第~334--335~页",
    "Chapter~V, Corollaries~(1.2) and~(1.3)": "第~V~章，推论~(1.2) 和~(1.3)",
    "Corollary~8.5.1": "推论~8.5.1",
    "Theorem~2.5 and caveat on p.~5": "定理~2.5 及第~5~页的限定说明",
    "pp.~6--7 and Remark~10.10": "第~6--7~页 和注~10.10",
    "proof of Theorem~24(L3)": "定理~24(L3) 的证明",
    "Notation~15": "记号~15",
    "Section~3": "第~3~节",
    "Example~3": "例~3",
    "Theorem~9.15": "定理~9.15",
    "Propositions~4.6 and~4.8": "命题~4.6 和~4.8",
    "Theorem~C": "定理~C",
    "Theorem~2.4.1(2) and Lemma~2.4.2": "定理~2.4.1(2) 和引理~2.4.2",
    "Theorem~3.2.10": "定理~3.2.10",
    "Proposition~A.1": "命题~A.1",
    "Lemma~3.4": "引理~3.4",
    "(5.5.1), (8.12.1)--(8.12.4)": "(5.5.1)，(8.12.1)--(8.12.4)",
    "(5.5.3)": "(5.5.3)",
    "(3.4.3.2)": "(3.4.3.2)",
    "Corollary~26(4)": "推论~26(4)",
    "Theorem~38": "定理~38",
    "Theorem~0.4": "定理~0.4",
    "Proposition~19": "命题~19",
    "Theorem~2.1.3": "定理~2.1.3",
    "Proposition~3.2": "命题~3.2",
    "Theorem~10.6": "定理~10.6",
    "Proposition~3.5": "命题~3.5",
    "(3.4.3.2), (5.5.3) and (8.12.1)--(8.12.4)": "(3.4.3.2)，(5.5.3) 和(8.12.1)--(8.12.4)",
    "proof of Theorem~1, pp.~480--482": "定理~1 的证明，第~480--482~页",
    "Equations~25.11.13, 25.15.5 and~25.15.9": "式~25.11.13，25.15.5 和~25.15.9",
    "Corollary~22.3": "推论~22.3",
    "Corollaries~20.2 and~22.3": "推论~20.2 和~22.3",
    "Theorem~2.7, (14)--(16)": "定理~2.7，(14)--(16)",
    "Sections~2.1--2.2": "第~2.1--2.2~节",
    "Corollary~14.3(2), p.~235": "推论~14.3(2)，第~235~页",
    "proof of Corollary~22.3": "推论~22.3 的证明",
    "Section~20": "第~20~节",
    "Section~2.1, Theorem~2.14 and Remark~2.15": "第~2.1~节，定理~2.14 和注~2.15",
    "Theorem~1.1 and Corollary~22.3": "定理~1.1 和推论~22.3",
    "Definition~1.2": "定义~1.2",
    "Corollary~6": "推论~6",
    "Lemmas~2.6--2.7": "引理~2.6--2.7",
    "Section~3.1": "第~3.1~节",
    "Proposition~4.17": "命题~4.17",
    "Lemma~1.8": "引理~1.8",
    "Section~3.1 and Proposition~32": "第~3.1~节 和命题~32",
    "Sections~1 and~3": "第~1~节和第~3~节",
    "proof of Theorem~14": "定理~14 的证明",
    "Proposition~6.1 and Lemma~6.2": "命题~6.1 和引理~6.2",
    "Proposition~A(ii)--(iii)": "命题~A(ii)--(iii)",
    "Chapter~I, Theorem~13.12": "第~I~章，定理~13.12",
    "Lemma~2.2": "引理~2.2",
    "Section~2, (2.4)": "第~2~节，(2.4)",
    "Theorem~7.1(b)": "定理~7.1(b)",
    "Assumption~4 and Conjecture~1": "假定~4 和猜想~1",
    "Lemma~4.9 and Proposition~5.1(a),(b)": "引理~4.9 和命题~5.1(a),(b)",
    "Hypothesis~1.2 and Theorem~1.4(a)": "假设~1.2 和定理~1.4(a)",
    "Chapter~IV, Section~3.4, Lemma~3": "第~IV~章，第~3.4~节，引理~3",
    "Theorem~3.2": "定理~3.2",
    "Propositions~3.3 and~4.14": "命题~3.3 和~4.14",
    "Section~9": "第~9~节",
    "Proposition~6.1": "命题~6.1",
    "Theorem~1.4, (1.9)": "定理~1.4，(1.9)",
    "Conjecture~1.2": "猜想~1.2",
    "Chapter~V": "第~V~章",
    "Proposition~22.1 and Corollary~22.3": "命题~22.1 和推论~22.3",
    "Theorem~2.3.4": "定理~2.3.4",
    "Equation~(3)": "式~(3)",
    "Lemma~A.2": "引理~A.2",
    "Section~2.1, Theorem~1": "第~2.1~节，定理~1",
    "Theorem~1.2(1)": "定理~1.2(1)",
    "Lemma~2.7(ii)": "引理~2.7(ii)",
    "Proposition~2.1 and Theorem~1.2": "命题~2.1 和定理~1.2",
    "Theorem~2.4": "定理~2.4",
    "proofs of Lemmas~7.2 and~7.3": "引理~7.2 和~7.3 的证明",
    "Theorem~B": "定理~B",
    "proof of Theorem~33.4": "定理~33.4 的证明",
    "Definition~2.4": "定义~2.4",
    "Equation~(3.2)": "式~(3.2)",
    "Theorem~7.3": "定理~7.3",
    "Equation~(32.1)": "式~(32.1)",
    "Sections~20--22": "第~20--22~节",
    "Definition~3.10 and Theorems~3.14, 3.16": "定义~3.10 和定理~3.14，3.16",
    "Theorem~3.21(a) and proof of (b)": "定理~3.21(a) 及第~(b)~项的证明",
    "Section~5.5": "第~5.5~节",
    "(1.2)": "(1.2)",
    "Definition~2.2": "定义~2.2",
    "Remark~2.3(b)": "注~2.3(b)",
    "Proposition~3.8": "命题~3.8",
    "(44)": "(44)",
    "Proposition~22.1": "命题~22.1",
    "Example~2.32": "例~2.32",
    "(2.4)--(2.5) and Proposition~4.1": "(2.4)--(2.5) 和命题~4.1",
    "Theorem~1.4(b)": "定理~1.4(b)",
    "Section~5.4, Proposition~21": "第~5.4~节，命题~21",
    "Theorem~19.2": "定理~19.2",
    "Section~17.3": "第~17.3~节",
    "Sections~8.2 and~12.2": "第~8.2~节和第~12.2~节",
    "Theorem~12.5(1),(4)": "定理~12.5(1),(4)",
    "Section~17.1": "第~17.1~节",
    "Lemma~17.5": "引理~17.5",
    "Theorem~12.5(3)": "定理~12.5(3)",
    "Section~1.1": "第~1.1~节",
    "Theorem~1.1.2(a),(b)": "定理~1.1.2(a),(b)",
    "Theorems~1.7--1.8": "定理~1.7--1.8",
    "Theorem~12.5(1)": "定理~12.5(1)",
    "Theorems~12.4(1)--(2) and~12.5(1)--(2)": "定理~12.4(1)--(2) 和~12.5(1)--(2)",
    "Proposition~17.2": "命题~17.2",
    "Sections~87.1 and~91.1 and Proposition~87.1": "第~87.1~节和第~91.1~节 和命题~87.1",
    "Section~10.11": "第~10.11~节",
    "Equation~(17.2) and Lemma~17.6": "式~(17.2) 和引理~17.6",
    "Equation~(17.1)": "式~(17.1)",
    "Equation~(17.5)": "式~(17.5)",
    "Theorem~12.4": "定理~12.4",
    "Equation~(16.4)": "式~(16.4)",
    "Theorem~1, pp.~611--612": "定理~1，第~611--612~页",
    "Theorem~13.5(2)": "定理~13.5(2)",
    "Equation~(17.4)": "式~(17.4)",
    "Proposition~15.17": "命题~15.17",
    "Theorem~6(a) and Corollary~2(b) on p.~497": "第~497~页的定理~6(a) 和推论~2(b)",
    "(15.6.3), Sections~15.7--15.8": "(15.6.3)，第~15.7--15.8~节",
    "Section~4.2.3": "第~4.2.3~节",
    "Section~4.1.1(iii)": "第~4.1.1(iii)~节",
    "Remark~4.1.2": "注~4.1.2",
    "Proposition~1.3(1)(ii), (15.4.1)": "命题~1.3(1)(ii)，(15.4.1)",
    "Sections~4.2.2--4.2.4, Theorem~4.3.1": "第~4.2.2--4.2.4~节，定理~4.3.1",
    "p.~259": "第~259~页",
    "(13.7.1), p.~227": "(13.7.1)，第~227~页",
    "Section~15.14": "第~15.14~节",
    "Proposition~15.21": "命题~15.21",
    "Theorem~5.3": "定理~5.3",
    "Lemma~4.7": "引理~4.7",
    "Proposition~2.5": "命题~2.5",
    "Example~3.11, (3.11.1)": "例~3.11，(3.11.1)",
    "(3.5), p.~17": "(3.5)，第~17~页",
    "Section~3.6, p.~20": "第~3.6~节，第~20~页",
    "Lemma~4.1": "引理~4.1",
    "Proposition~3.1 and Definition~3.2": "命题~3.1 和定义~3.2",
    "Equation~(5.3)": "式~(5.3)",
    "Equation~(5.4)": "式~(5.4)",
    "Theorem~12.5(1), p.~221": "定理~12.5(1)，第~221~页",
    "Section~13.9 and (13.10.1), pp.~229--230": "第~13.9~节 和(13.10.1)，第~229--230~页",
    "Remark~16.5": "注~16.5",
    "Theorem~9.5": "定理~9.5",
    "Section~5.5 and proof of Lemma~7.19, p.~178": "第~5.5~节及引理~7.19 的证明，第~178~页",
    "(13.12.4)": "(13.12.4)",
    "Lemma~13.11(2)": "引理~13.11(2)",
    "(4.2.4) and the diagonal formula in (5.7.2)": "式~(4.2.4) 和式~(5.7.2) 中的对角公式",
    "Section~4.5": "第~4.5~节",
    "Sections~4.10, 6.3 and~9.4": "第~4.10、6.3 和~9.4~节",
    "Theorem~12.4(1)--(2)": "定理~12.4(1)--(2)",
    "(12.2.1), p.~220": "(12.2.1)，第~220~页",
    "Conjecture~17.6": "猜想~17.6",
    "Theorem~7.4, or Theorem~5.3.1 of the preprint": "定理~7.4，或预印本的定理~5.3.1",
    "Proposition~7.19 and Conjecture~7.21 of the preprint, v2": "预印本第~2~版的命题~7.19 和猜想~7.21",
    "Proposition~5.2.3(ii) of the preprint": "预印本的命题~5.2.3(ii)",
    "Definition~7.13 and Proposition~7.17 of v2": "第~2~版的定义~7.13 和命题~7.17",
    "Proposition~12": "命题~12",
    "Theorem~12.4(3)": "定理~12.4(3)",
    "Proposition~7.6 of the preprint, v2": "预印本第~2~版的命题~7.6",
    "Definition~23.1 and Theorem~23.2": "定义~23.1 和定理~23.2",
    "Section~3.2": "第~3.2~节",
    "Definition~23.1": "定义~23.1",
    "Propositions~1 and~2, Corollary~4": "命题~1 和~2，推论~4",
    "Theorem~10.2": "定理~10.2",
    "(23.4)": "(23.4)",
    "Lemma~23.3": "引理~23.3",
    "Theorem~8.1": "定理~8.1",
    "Corollary~50.2": "推论~50.2",
    "Proposition~5": "命题~5",
    "Corollary~1.2": "推论~1.2",
    "proof of Satz~5, pp.~362--363": "定理~5 的证明，第~362--363~页",
    "Proposition~46.1": "命题~46.1",
    "Proposition~4.7": "命题~4.7",
    "proof of Theorem~1.1(ii)": "定理~1.1(ii) 的证明",
    "Chapter~IV, Section~3, Proposition~14": "第~IV~章，第~3~节，命题~14",
    "Section~2.4": "第~2.4~节",
    "Section~50.5": "第~50.5~节",
    "Lemma~25.1": "引理~25.1",
    "Corollary~10.3": "推论~10.3",
    "Section~10.3": "第~10.3~节",
    "Satz~3": "定理~3",
    "S\\\"atze~3 and~4": "定理~3 和~4",
    "Korollar~2 after Satz~4": "定理~4 后的推论~2",
    "Theorem~3.9": "定理~3.9",
    "Theorem~2.1 of v4": "第~4~版的定理~2.1",
    "Proposition~51.3 and its proof": "命题~51.3 及其证明",
    "Theorems~44.2 and~41.4": "定理~44.2 和~41.4",
    "Equation~(51.4)": "式~(51.4)",
    "Theorem~9.3.1": "定理~9.3.1",
    "Theorem~44.2": "定理~44.2",
    "Theorem~51.2": "定理~51.2",
    "Corollary~44.3": "推论~44.3",
    "Theorems~2 and~3": "定理~2 和~3",
    "Corollary~51.5": "推论~51.5",
    "Conjectures~1.2 and~1.3": "猜想~1.2 和~1.3",
    "Section~1.2": "第~1.2~节",
    "Theorem~1.0.2": "定理~1.0.2",
    "Corollary~9.5": "推论~9.5",
    "Corollary~10.3 and the discussion following it": "推论~10.3 及其后的讨论",
    "Th\\'eor\\`eme~1.6": "定理~1.6",
    "Theorem~1, Lemma~1 and p.~823": "定理~1，引理~1 和第~823~页",
    "(17)--(18)": "(17)--(18)",
    "(21)": "(21)",
    "Section~5.4, Example~4": "第~5.4~节，例~4",
    "Section~44": "第~44~节",
    "pp.~187--190": "第~187--190~页",
    "p.~225": "第~225~页",
    "pp.~395--399": "第~395--399~页",
    "Theorem~2": "定理~2",
    "p.~2 of the preprint": "预印本第~2~页",
    "Korollar~1 following Satz~4": "定理~4 后的推论~1",
    "Proposition~2.6 and Corollary~2.8": "命题~2.6 和推论~2.8",
    "Section~45.3": "第~45.3~节",
    "Definition~45.1": "定义~45.1",
    "Corollary~47.3": "推论~47.3",
    "Theorems~1 and~2": "定理~1 和~2",
    "Corollary~1.2 with $k=1$": "推论~1.2，取 $k=1$",
    "Section~4, Theorem~3, (11)": "第~4~节，定理~3，(11)",
    "Theorem~2.2": "定理~2.2",
    "p.~667, (1.2)": "第~667~页，(1.2)",
    "Section~6.3, p.~123": "第~6.3~节，第~123~页",
    "Lemma~47.6": "引理~47.6",
    "pp.~202--203": "第~202--203~页",
    "Section~47.1": "第~47.1~节",
    "Equations~(45.1) and~(45.2)": "式~(45.1) 和~(45.2)",
    "Lemma~47.6 and its proof": "引理~47.6 及其证明",
    "Definition~3.3": "定义~3.3",
    "Section~4": "第~4~节",
    "Satz~3 and Korollar~1 following Satz~4": "定理~3 和定理~4 后的推论~1",
    "Remark~10.3": "注~10.3",
    "Lemma~2.6 and its example": "引理~2.6 及其例子",
    "Definition~3.3, Lemma~3.4": "定义~3.3，引理~3.4",
    "Definition~3.1 in the author version": "作者版的定义~3.1",
    "Definition~3.1 in the author version on Long's website": "Long 网站所载作者版的定义~3.1",
    "Theorem~1(3)": "定理~1(3)",
    "Theorem~10.1": "定理~10.1",
    "p.~2": "第~2~页",
    "Theorems~8.3.1 and~8.3.3": "定理~8.3.1 和~8.3.3",
    "Theorem-Definition~A": "定理-定义~A",
    "Proposition~2.1 and Theorem~2.3 of the preprint": "预印本的命题~2.1 和定理~2.3",
    "Remark~8.3.2": "注~8.3.2",
    "p.~9": "第~9~页",
    "Lemma~8.5.5": "引理~8.5.5",
    "Theorem~5(1), p.~393": "定理~5(1)，第~393~页",
    "Equation~(11)": "式~(11)",
    "Theorem~9.7, constant test": "定理~9.7，常数检验",
    "Theorems~3.18 and 5.10": "定理~3.18 和~5.10",
    "Theorem~46.2": "定理~46.2",
    "Section~49": "第~49~节",
    "Corollary~49.3": "推论~49.3",
    "Section~4, Theorem~4.4": "第~4~节，定理~4.4",
    "p.~1208": "第~1208~页",
    "Theorem~1(ii), (1)--(2)": "定理~1(ii)，(1)--(2)",
    "p.~97, example (a)": "第~97~页，例~(a)",
    "Theorem~4.3": "定理~4.3",
    "Theorems~II.9.1--II.9.2": "定理~II.9.1--II.9.2",
    "1950 thesis, Sections~2.5 and~4.4--4.5": "1950 年学位论文，第~2.5~节和第~4.4--4.5~节",
    "Chapter~VI, Corollary to Proposition~4": "第~VI~章，命题~4 的推论",
    "Section~5.4.4": "第~5.4.4~节",
    "Chapter~I, Theorem~14.3": "第~I~章，定理~14.3",
    "Theorem~3.23": "定理~3.23",
    "Proposition~7": "命题~7",
    "Theorem~5 and Corollary~7": "定理~5 和推论~7",
    "Lemma~2.10": "引理~2.10",
    "Lemmas~2.14--2.15": "引理~2.14--2.15",
    "Section~5": "第~5~节",
    "Corollary~2.5": "推论~2.5",
    "v1, Lemmas~6.8--6.9": "v1，引理~6.8--6.9",
    "Theorem~1.7": "定理~1.7",
    "pp.~235--236": "第~235--236~页",
    "Lemma~4.1 and Proposition~4.2": "引理~4.1 和命题~4.2",
    "Proposition~4.6": "命题~4.6",
    "Sections~9.5--9.6": "第~9.5--9.6~节",
    "p.~11, sentence before (4.2) and (4.2)": "第~11~页，式~(4.2) 前一句及式~(4.2)",
    "Theorem~7.4": "定理~7.4",
    "Theorem~3.6 of the preprint": "预印本的定理~3.6",
    "Proposition~4.6 and Lemma~4.7": "命题~4.6 和引理~4.7",
    "Equation~(4.6)": "式~(4.6)",
    "Sections~1 and~3.2": "第~1~节和第~3.2~节",
    "Section~1.4": "第~1.4~节",
    "Theorem~9.2.8 and proof of Theorem~9.3.1": "定理~9.2.8 和定理~9.3.1 的证明",
    "Proposition~23.5": "命题~23.5",
    "Section~9.6": "第~9.6~节",
    "Lemma~9.2.6": "引理~9.2.6",
    "Definition~9.2.3 and proof of Lemma~9.2.5": "定义~9.2.3 和引理~9.2.5 的证明",
    "Corollary~2.2": "推论~2.2",
    "Lemma~7.5.15": "引理~7.5.15",
    "Theorem~9.2.8": "定理~9.2.8",
    "Lemma~9.2.7": "引理~9.2.7",
    "Section~9.2": "第~9.2~节",
    "proof of Proposition~3.2": "命题~3.2 的证明",
    "proof of Proposition~9.1.12": "命题~9.1.12 的证明",
    "Proposition~3.1.1": "命题~3.1.1",
    "proof of Theorem~9.2.8": "定理~9.2.8 的证明",
    "Proposition~9.1.11": "命题~9.1.11",
    "Theorem~7.2.1": "定理~7.2.1",
    "Proposition~7.7.1": "命题~7.7.1",
    "Section~7.9": "第~7.9~节",
    "Chapter~III, Definition~1.2 and Theorems~4.2(e) and~5.1": "第~III~章，定义~1.2 和定理~4.2(e) 和~5.1",
    "Chapter~I, Section~7": "第~I~章，第~7~节",
    "Theorem~4.4.2": "定理~4.4.2",
    "Section~8.1": "第~8.1~节",
    "Chapter~III, Theorems~4.2(d) and~5.1": "第~III~章，定理~4.2(d) 和~5.1",
    "Chapter~III, (2.4)": "第~III~章，(2.4)",
    "Theorem~2.1.1(2)": "定理~2.1.1(2)",
    "Chapter~III, Theorems~4.2(a),(b) and~5.1": "第~III~章，定理~4.2(a),(b) 和~5.1",
    "Theorem~8.6": "定理~8.6",
    "Chapter~III, Definitions~1.2 and~6.1, Theorems~4.2(e) and~5.1": "第~III~章，定义~1.2 和~6.1，定理~4.2(e) 和~5.1",
    "Chapter~III, (6.1)": "第~III~章，(6.1)",
    "Chapter~III, (6.2)": "第~III~章，(6.2)",
    "(3.17)": "(3.17)",
    "Theorem~D(a),(b)": "定理~D(a),(b)",
    "Theorem~B(a)": "定理~B(a)",
    "Proposition~4.1": "命题~4.1",
    "p.~462": "第~462~页",
    "Chapter~III, Section~2, (2.2) and after (2.3)": "第~III~章第~2~节，式~(2.2) 和式~(2.3) 之后",
    "Remark~6.1.8(a), Proposition~7.3.1 and Theorem~7.4.1": "注~6.1.8(a)，命题~7.3.1 和定理~7.4.1",
    "p.~466": "第~466~页",
    "Section~1.4.1": "第~1.4.1~节",
    "p.~472": "第~472~页",
    "p.~6": "第~6~页",
    "Sections~0.2--0.4": "第~0.2--0.4~节",
    "Section~0.4": "第~0.4~节",
    "Theorems~16.6 and~17.9": "定理~16.6 和~17.9",
    "Section~1.14": "第~1.14~节",
    "Theorem~2.9.3 and Lemma~2.6.1(2)": "定理~2.9.3 和引理~2.6.1(2)",
    "Section~2.6": "第~2.6~节",
    "p.~190": "第~190~页",
    "p.~464": "第~464~页",
    "Theorem~8.4.1(4)": "定理~8.4.1(4)",
    "Hypothesis~4.2 and Theorems~4.6 and~4.11": "假设~4.2 和定理~4.6 和~4.11",
    "p.~192 and Section~2.9": "第~192~页 和第~2.9~节",
    "Theorem~2.1.1(2),(4)": "定理~2.1.1(2),(4)",
    "Proposition~2.8.1": "命题~2.8.1",
    "Theorem~8.4.1": "定理~8.4.1",
    "Lemma~7.5.22": "引理~7.5.22",
    "Lemma~7.5.18, p.~398": "引理~7.5.18，第~398~页",
    "Propositions~2.4.6 and~2.4.12, Definition~2.4.11 and Section~2.4.23": "命题~2.4.6 和~2.4.12，定义~2.4.11 和第~2.4.23~节",
    "pp.~451--453": "第~451--453~页",
    "Corollary~8.2.2": "推论~8.2.2",
    "Section~2.9, Lemma~2.9.1": "第~2.9~节，引理~2.9.1",
    "Corollary~7.9.6(3)": "推论~7.9.6(3)",
    "Theorems~4.6 and~4.11, (4.17)": "定理~4.6 和~4.11，(4.17)",
    "pp.~189, 194--195": "第~189、194--195~页",
    "Remark~9.1.4": "注~9.1.4",
    "proof of Lemma~1.3.2(1), pp.~521--522": "引理~1.3.2(1) 的证明，第~521--522~页",
    "Chapter~III, (2.4), Theorems~4.2(d) and~5.1": "第~III~章，(2.4)，定理~4.2(d) 和~5.1",
    "p.~452": "第~452~页",
    "Theorem~5.2": "定理~5.2",
    "Theorem~2.9.3": "定理~2.9.3",
    "Lemma~2.5.1": "引理~2.5.1",
    "Theorem~4.6": "定理~4.6",
    "Lemma~8.3.2 and Definition~9.1.8": "引理~8.3.2 和定义~9.1.8",
    "Remark~9.1.7": "注~9.1.7",
    "Proposition~1 and Section~2": "命题~1 和第~2~节",
    "(7.27), Theorems~7.28--7.29 and Section~8 of the preprint": "预印本的式~(7.27)、定理~7.28--7.29 及第~8~节",
    "p.~18, after (4.12)": "第~18~页，式~(4.12) 之后",
    "Chapter~III, Section~6": "第~III~章，第~6~节",
    "Equation~(2.4)": "式~(2.4)",
}

CITE = re.compile(r"\\cite\[([^]]+)\](?=\{)")
EVENT = re.compile(
    r"\\begin\{(equation\*?|align\*?|gather\*?|multline\*?|alignat\*?|tikzpicture|tabular\*?|longtable)\}.*?\\end\{\1\}"
    r"|\\\[.*?\\\]|(?<!\\)\$.*?(?<!\\)\$|\\\(.*?\\\)"
    r"|\\Crefrange\{[^{}]*\}\{[^{}]*\}|\\hyperref\[[^]]+\]"
    r"|\\(?:ref|Cref|cref|eqref|label|pageref|cite)(?:\[[^]]*\])?\{[^{}]+\}"
    r"|\\(?:addtocounter|setcounter)\{[^{}]+\}\{[^{}]+\}"
    r"|\\(?:stepcounter|refstepcounter|begin|end)\{[^}]+\}"
    r"|\\(?:inArtin|inElliptic|inPeriods|inBSD|ixpair|href|hypertarget)\{[^{}]*\}\{[^{}]*\}"
    r"|\\(?:ixpage|ixhead|getpagerefnumber)\{[^{}]*\}"
    r"|\\(?:ixsubterm|ixterm|ixparent|claim|introProofTag|hypertarget|phantomsection|footnotemark|footnotetext)\b"
    r"|\\(?:part|section|subsection|subsubsection|paragraph|caption|tableofcontents|qed|item|footnote|par)\b",
    re.S,
)


def translate_markers(src):
    def locator(match):
        key = " ".join(match[1].split())
        if key not in LOCATORS:
            raise ValueError(f"Unreviewed reference locator in 0764: {key}")
        return r"\cite[" + LOCATORS[key] + "]"
    for en, zh in PREDICATES.items():
        src = src.replace(en, zh)
    return CITE.sub(locator, src)


def event_rows(src):
    """Compare all formula tokens in order with the surrounding references and counters."""
    return [[tuple(re.findall(r"\\[A-Za-z]+|\\.|[^\s]", m[0])) for m in EVENT.finditer(block)]
            for block in re.split(r"\n\s*\n", src.strip())]


def figure_tokens(src):
    """Include the interiors of multi-paragraph TikZ drawings in full."""
    drawings = re.findall(r"\\begin\{tikzpicture\}.*?\\end\{tikzpicture\}", src, re.S)
    return [tuple(re.findall(r"\\[A-Za-z]+|\\.|[^\s]", x)) for x in drawings]


def statement_aliases(header):
    """TeX Live 2025 needs the original local alias for every shared counter."""
    calls = re.findall(r"\\forcsvlist\{\\reservehead\}\{([^{}]*)\}", header)
    kinds = ["theorem", "lemma", "proposition", "corollary", "definition", "example", "remark"]
    hook = r"\AtBeginEnvironment{#1}{\crefalias{theorem}{#1}}"
    if (header.count(hook) != 1 or len(calls) != 1 or
            sorted(calls[0].split(",")) != sorted(kinds)):
        raise ValueError("0764 shared statement reference types changed")


def prepare(pa, a, pb, b):
    statement_aliases(pa)
    statement_aliases(pb)
    for en, zh in COMPANIONS.items():
        if pa.count(en) != 1 or pb.count(zh) != 1:
            raise ValueError("Companion URL or named destination rule changed")
        pa = pa.replace(en, zh)
    for header in pa, pb:
        if header.count(r"\date{}") != 1 or header.count(r"\author{OpenAI}") != 1:
            raise ValueError("0764 author or empty date changed")
    if r"\title{Artin 扭曲与等变 Birch–Swinnerton-Dyer 猜想}" not in pb:
        raise ValueError("0764 title changed")
    for m in (r"\\Declare(?:MathSymbol|SymbolFont|FontShape|FontFamily).*\{(?:shasymbols|shacyr)\}.*",
              r"\\DeclareMathSymbol\{\\Sha\}.*", r"\\SetSymbolFont\{shasymbols\}.*"):
        if re.findall(m, pa) != re.findall(m, pb):
            raise ValueError("0764 Sha declaration changed")
    for declaration in (
            r"\newcommand{\zhrefname}[2]{\crefname{#1}{#2}{#2}\Crefname{#1}{#2}{#2}}",
            "\\newcommand{\\reservehead}[1]{\n  \\AtBeginEnvironment{#1}{\\crefalias{theorem}{#1}}\n  \\BeforeBeginEnvironment{#1}{\\Needspace{3.5\\baselineskip}}}"):
        if pb.count(declaration) != 1:
            raise ValueError("0764 Chinese reference / page layout macro changed")
        pb = pb.replace(declaration, "")
    # amsart defers theorem link creation to the printed head. In ctexart
    # each environment uses its own alias for the shared theorem counter.
    hook = r"\newcommand{\statementcounter}{theorem}"
    if pa.count(hook) != 1 or r"\newcommand{\statementcounter}" in pb:
        raise ValueError("0764 statement counter changed")
    pa = pa.replace(hook, "")
    reserve = ("\\newcommand{\\reservehead}[1]{\n"
               "  \\AtBeginEnvironment{#1}{\\crefalias{theorem}{#1}}\n"
               "  \\BeforeBeginEnvironment{#1}{\\ReserveHeading{3.5\\baselineskip}}}")
    if pa.count(reserve) != 1:
        raise ValueError("0764 English theorem heading macro changed")
    pa = pa.replace(reserve, "")
    for header in pa, pb:
        if header.count(r"\renewcommand{\thepart}{\Roman{part}}") != 1:
            raise ValueError("0764 part counter changed")
    if a.count(WRAPPER) != 1 or b.count(r"\maketitle") != 1:
        raise ValueError("0764 title wrapper changed")
    a = a.replace(WRAPPER, "").replace(
        "\\pdfbookmark[1]{Title and abstract}{cover}\n",
        "\\pdfbookmark[1]{题名与摘要}{cover}\n\\maketitle\n")
    a = a.replace(r"\pdfbookmark[0]{Contents}{contentsmark}", r"\pdfbookmark[0]{目录}{contentsmark}")
    if not all(b.count(x) == 1 for x in (r"\pdfbookmark[0]{目录}{contentsmark}",
                                          r"\pdfbookmark[1]{题名与摘要}{cover}",
                                          r"\section{引言}\label{sec:intro}")):
        raise ValueError("0764 front matter changed")
    for en, zh in (("Companion papers", "配套论文"), ("Other references", "其他参考文献")):
        if b.count(r"\textit{" + zh + "}") != 1:
            raise ValueError("0764 bibliography heading changed")
        a = a.replace(r"\textit{" + en + "}", r"\textit{" + zh + "}")
    begin = r"\begin{thebibliography}"
    running = "\\markboth{记号与术语索引}{记号与术语索引}\n"
    guard = "\\par}\n\\nopagebreak[4]\n译名《"
    if b.count(running) != 1 or b.count(guard) != 16:
        raise ValueError("0764 index header or bibliography page break changed")
    b = b.replace(running, "").replace(guard, "\\par}\n译名《")
    index = r"\label{index:terms}"
    for marker, title, prefix in ((index, "记号与术语索引", False), (begin, "参考文献", True)):
        command = r"\addcontentsline{toc}{section}{" + title + "}"
        pair = command + "\n" + marker if prefix else marker + "\n" + command
        if b.count(pair) != 1 or b.count(command) != 1:
            raise ValueError("0764 contents target missing: " + title)
        b = b.replace(pair, marker)
    a = translate_markers(a)
    if figure_tokens(a) != figure_tokens(b):
        raise ValueError("0764 TikZ token mismatch")
    left, right = (s.split(begin, 1)[0] for s in (a, b))
    check_index(left, right)
    ea, eb = map(event_rows, (left, right))
    if ea != eb:
        i = next((i for i, (x, y) in enumerate(zip(ea, eb), 1) if x != y),
                 min(len(ea), len(eb)) + 1)
        raise ValueError(f"0764 event mismatch in paragraph {i}")
    # The #1 of \hyperref inside \ixpage is a formal parameter, not a
    # document label. Check the definition and every actual target before
    # excluding just the macro definition from the generic reference scan.
    page = r"\newcommand{\ixpage}[1]{\hyperref[#1]{\pageref*{#1}}}"
    for source in (left, right):
        if source.count(page) != 1:
            raise ValueError("0764 index link macro changed")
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
    if len(pages) != 292 or len(pairs) != 40 or not targets <= labels:
        raise ValueError("0764 missing index page, pair or referenced label")
    return targets


def check_index(a, b):
    """Protect the index code as well as the order and grouping of page links."""
    for src in (a, b):
        if src.count(r"\newcommand{\ixpage}") != 1 or src.count(r"\begin{multicols}") != 1:
            raise ValueError("0764 missing index")
    def code(src):
        index = src.split(r"\newcommand{\ixpage}")[1].split(r"\ixhead{A}")[0]
        return re.findall(r"\\[A-Za-z]+|\\.|[^\s]", index)
    if code(a) != code(b):
        raise ValueError("0764 index page macro changed")
    key = r"\\ix(?:page|pair)\{[^}]+\}(?:\{[^}]+\})?"
    def entries(src):
        pieces = re.split(r"(?=\\ix(?:subterm|term|parent|head)\{)", src.split(r"\begin{multicols}")[1])
        return [(p.split("{", 1)[0], re.findall(key, p)) for p in pieces[1:]]
    if entries(a) != entries(b):
        raise ValueError("0764 index link changed")


def verify_titles(a, b):
    """Keep original bibliography and check both titles in compound entries."""
    pattern = r"(?m)^\\bibitem(?:\[[^]]*\])?\{([^}]+)\}"
    def refs(src):
        return re.split(pattern, src.split(r"\begin{thebibliography}")[1])[1:]
    en, zh = refs(a), refs(b)
    if len(en) != 462 or en[::2] != zh[::2]:
        raise ValueError("0764 bibliography keys changed")
    line = re.compile(r"(?m)^译名《([^》\n]+)》。(?:(载于|另见)《([^》\n]+)》。)?([^\n]*)$")
    def math(src):
        return [re.findall(r"\\[A-Za-z]+|\\.|[^\s]", m[0])
                for m in re.finditer(r"(?<!\\)\$.*?(?<!\\)\$|\\\(.*?\\\)", src, re.S)]
    for key, x, y in zip(en[::2], en[1::2], zh[1::2]):
        found = line.findall(y)
        if len(found) != 1 or line.sub("", y).split() != x.split():
            raise ValueError("0764 original bibliography altered: " + key)
        title, conjunction, work, note = found[0]
        kind = ("另见" if key == "FujiiShort" else "载于") if x.count(r"\emph{") == 2 else ""
        if (kind != conjunction or not re.search(r"[\u4e00-\u9fff]", title)
                or (kind and not re.search(r"[\u4e00-\u9fff]", work))
                or math(title + " " + work) != math(x) or re.search(r"[\\$]", note)):
            raise ValueError("0764 Chinese title or title math changed: " + key)
    # The shared checker expects just the first title on its own line.
    return line.sub(lambda m: "译名《" + m[1] + "》。", b)
