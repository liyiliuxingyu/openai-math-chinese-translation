"""Structural checks for the 25 December edition of paper 0759."""
import re

from artin_interpolation import WRAPPER
from bsd_equivariant import check_index, figure_tokens, statement_aliases

LINKS = {
    "\\newcommand{\\inConstruction}[2]{\\href{../Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/paper.pdf\\##1.#2}{#2}}": "\\newcommand{\\inConstruction}[2]{\\href{https://raw.githubusercontent.com/openai/math/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/paper.pdf\\#nameddest=#1.#2}{#2}}",
    "\\newcommand{\\inPeriods}[2]{\\href{../Synthetic-arithmetic-cohomology-III-Periods-heights-and-regulators-December-25-2026/paper.pdf\\##1.#2}{#2}}": "\\newcommand{\\inPeriods}[2]{\\href{https://raw.githubusercontent.com/openai/math/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-III-Periods-heights-and-regulators-December-25-2026/paper.pdf\\#nameddest=#1.#2}{#2}}",
    "\\newcommand{\\inLFunctions}[2]{\\href{../Synthetic-arithmetic-cohomology-IV-L-functions-of-abelian-varieties-December-25-2026/paper.pdf\\##1.#2}{#2}}": "\\newcommand{\\inLFunctions}[2]{\\href{https://raw.githubusercontent.com/openai/math/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-IV-L-functions-of-abelian-varieties-December-25-2026/paper.pdf\\#nameddest=#1.#2}{#2}}"
}
RESERVE = "\\newcommand{\\reservehead}[1]{\n  \\AtBeginEnvironment{#1}{\\crefalias{theorem}{#1}}\n  \\BeforeBeginEnvironment{#1}{\\Needspace{3.5\\baselineskip}}}"
PREDICATES = {
    "\\text{from }": "\\text{来自 }",
    "\\text{if }": "\\text{若 }",
    "\\text{in }[0,\\infty].": "\\text{极限取于 }[0,\\infty].",
    "\\text{for some }s,t>0": "\\text{对某些 }s,t>0",
    "\\text{ strict}": "\\text{ 严格}",
    "\\text{otherwise}": "\\text{其他情形}",
    "\\text{locally has radius }": "\\text{在局部的半径为 }",
    "\\text{for every prime }": "\\text{对每个素数 }",
    "\\text{lattice measure for }\\Lambda(L)": "\\Lambda(L)\\text{ 的格测度}",
    "\\text{Grade of } E^j/Z_E^j": "E^j/Z_E^j\\text{ 的分次商}",
    "\\text{Grade of } Z_E^{j+1}": "Z_E^{j+1}\\text{ 的分次商}",
    "v\\text{ finite}": "v\\text{ 为有限素位}",
    "\\text{at every prime }": "\\text{对每个素数 }",
    "\\text{ for all }": "\\text{ 对所有 }",
    "\\text{in }\\mathsf A.": "\\text{取在 }\\mathsf A\\text{ 中}.",
    "\\mathrm{matching}": "\\text{为匹配}",
    "{Deleted join}": "{删联结}",
    "{Row over the target vertex $A_1$}": "{目标顶点 $A_1$ 上方的行}",
    "\\text{mark mass}": "\\text{标记质量}",
    "\\text{leaves }": "\\text{叶 }",
    "\\text{edge mass at }i": "\\text{边在 }i\\text{ 处的质量}",
    "\\text{exterior }j": "\\text{外部轴 }j",
    "i\\text{ leaf}": "i\\text{ 为叶}",
    "\\text{sending ambient sheaf}": "\\text{发送端环境层}",
    "\\text{sending test sheaf}": "\\text{发送端检验层}",
    "\\text{receiving ambient sheaf}": "\\text{接收端环境层}",
    "\\text{receiving test sheaf}": "\\text{接收端检验层}",
    "\\text{ sending leaf}": "\\text{ 为发送端的叶}",
    "\\text{measured $L_A$ row}": "\\text{测量所得的 $L_A$ 行}",
    "\\text{global at }S": "\\text{整体项，素位集为 }S",
    "\\text{unramified at }q": "\\text{非分歧项，素位为 }q",
    "\\text{local at }q": "\\text{局部项，素位为 }q",
    "{\\rm active}": "\\text{活跃}",
    "{\\rm spectator}": "\\text{附加}",
    "\\text{phases }": "\\text{相位 }",
    "Right endpoint & Role of $i$ & Further operation": "右端点 & $i$ 的角色 & 进一步操作",
    "& spectator & add a signed uniform pin of duration $c_i h_i-w_i$": "& 附加顶点 & 添入持续时间为 $c_i h_i-w_i$ 的带符号均匀钉扎",
    "& active & project to the tile on $i$": "& 活跃顶点 & 投影到 $i$ 上的片",
    "{both basic}": "{均在基本区间}",
    "{$j$ high}": "{$j$ 处为高指数}",
    "{$i$ high}": "{$i$ 处为高指数}",
    "\\text{distinct}": "\\text{两两不同}",
    "\\text{pinned }": "\\text{已钉扎的 }",
    "\\text{free }": "\\text{自由的 }",
    "\\text{length of the intersection}": "\\text{交的长度}",
    "\\text{depth}": "\\text{深度}",
    "\\text{jet depth at }a_i": "\\text{在 }a_i\\text{ 处的喷射深度}",
    "\\text{is divisible by }x-iy\\text{ through }": "\\text{可被 }x-iy\\text{ 整除至 }",
    "\\text{ through }": "\\text{ 至阶 }",
    "\\text{or}": "\\text{或}",
    "\\mathrm{open}": "\\text{为开集}",
    "\\text{slices for }": "\\text{满足以下条件的切片：}",
    "{Diagonal tests}": "{对角检验}",
    "{Marker frequencies}": "{标记频率}",
    "\\text{joint map on }V": "V\\text{ 上的联合映射}",
    "\\text{for all residue constants at this level}": "\\text{对本层的所有剩余域常量}",
    "\\text{ active}": "\\text{ 为活跃轴}",
    "\\mathrm{event}": "\\text{事件}",
    "\\text{active }": "\\text{活跃轴 }",
    "\\text{spectators }": "\\text{附加轴 }",
    "\\text{original contact}": "\\text{原接触部分}",
    "\\text{extended contact of color }\\sigma": "\\text{颜色 }\\sigma\\text{ 的延长接触部分}",
    "{\\rm sampled}": "\\text{为采样点}",
    "_{\\rm atoms}": "_{\\text{原子}}",
    "\\text{and}": "\\text{与}",
    "\\text{for the Tate line}": "\\text{对于 Tate 线}",
    "\\text{for the Kummer extension}": "\\text{对于 Kummer 扩张}",
    "\\text{divides}": "\\text{整除}",
    "\\text{Galois action in the Laurent ring}": "\\text{Laurent 环中的 Galois 作用}",
    "\\text{analytic expression on disks}": "\\text{圆盘上的解析表达式}",
    "{toward the boundary}": "{趋向边界}",
    "{circle $r_{\\idx}$}": "{圆周 $r_{\\idx}$}",
    "\\text{integral}": "\\text{为整矩阵}",
    "\\text{in } F(P+Q).": "\\text{在 } F(P+Q)\\text{ 中}.",
    "\\text{ on the axis}": "\\text{ 在该轴上}",
    "\\text{word at }D": "\\text{插入字在 }D\\text{ 处}",
    "\\ell\\text{ good}": "\\ell\\text{ 为好素数}",
    "\\ell\\text{ not good}": "\\ell\\text{ 不是好素数}",
    "\\text{null}": "\\text{为零能接缝}",
    "\\mathrm{outward}": "\\text{去程}",
    "\\mathrm{return}": "\\text{回程}",
    "\\text{Cut}": "\\text{截切}",
    "\\text{Twist of the lift}": "\\text{提升的扭曲}",
    "\\text{Tate axis}": "\\text{Tate 轴}",
    "\\text{Null seam}": "\\text{零能接缝}",
    "\\text{Zero width}": "\\text{宽度为零的轴}",
    "\\text{continuation}": "\\text{延拓}",
    "\\text{cutoff reduction}": "\\text{降低截断值}",
    "\\text{inside }L/m": "\\text{在 }L/m\\text{ 中}",
    "Choice of arcs & Effect on vertex data": "弧的选取 & 对顶点数据的作用",
    ", one per root & Finite prefixes detect the solution.": "，每个根取一条 & 用有限前缀即可检测解。",
    "Edges of a firm scheme & Differences vanish modulo meromorphic sections.": "一个稳固配置的各条边 & 模去亚纯截面后，各差为零。",
    ", one per root & Leaf poles give arbitrarily small root pole bounds.": "，每个根取一条 & 叶极点给出任意小的根极点界。",
    "\\text{ a finite admissible embedding}": "\\text{ 为有限容许嵌入}",
    "{shifted local on $B$}": "{$B$ 上移位后的局部复形}",
    "{compact on $B$}": "{$B$ 上的紧支撑复形}",
    "{shifted local on $B/M$}": "{$B/M$ 上移位后的局部复形}",
    "{compact on $B/M$}": "{$B/M$ 上的紧支撑复形}",
    "P\\text{ odd}": "P\\text{ 为奇数}",
    "P\\text{ even}": "P\\text{ 为偶数}",
    "\\text{for some absolute }": "\\text{对某个绝对常数 }",
    "{all phases}": "{全部相位}",
    "{even numerator}": "{分子为偶数}",
    "{odd numerator}": "{分子为奇数}",
    "\\text{for every $i$ and every block $B$ disjoint from $S$}": "\\text{对每个 $i$ 及每个与 $S$ 不交的块 $B$}",
    "\\text{rank of top quotient}": "\\text{最高次商的秩}",
    "\\text{in }L^1(dc)": "\\text{在 }L^1(dc)\\text{ 中}",
    "{slope $1$}": "{斜率 $1$}",
    "{slope $3$}": "{斜率 $3$}",
    "\\text{in }\\operatorname{As}(E)": "\\text{在 }\\operatorname{As}(E)\\text{ 中}",
    "\\mathrm{on\\ constants}": "\\text{作用于常量}",
    "\\text{outgoing in }X": "X\\text{ 中的源直和项}",
    "\\text{incoming in }X": "X\\text{ 中的目标直和项}",
    "\\text{outgoing in }Y[1]": "Y[1]\\text{ 中的源直和项}",
    "\\text{incoming in }Y[1]": "Y[1]\\text{ 中的目标直和项}",
    "\\text{in }\\mathcal H": "\\text{在 }\\mathcal H\\text{ 中}",
    "\\text{in }L^1\\quad": "\\text{在 }L^1\\text{ 中}\\quad",
    "\\text{almost everywhere}": "\\text{几乎处处}",
    "{input position}": "{输入位置}",
    "{output position}": "{输出位置}",
    "{entry common to both shifts}": "{两种移位共有的矩阵元}",
    "{cyclic shift only}": "{仅见于循环移位}",
    "{truncated shift only}": "{仅见于截断移位}",
    "\\mathrm{even}": "\\text{为偶数}",
    "\\mathrm{odd}": "\\text{为奇数}",
    "\\text{intersection of cuts}": "\\text{各截集的交}",
    "\\text{under}": "\\text{经映射}",
    "\\text{by}": "\\text{经映射}",
    "\\text{whenever both terms on the right are positive}": "\\text{只要右端两项均为正}",
    "\\text{input}": "\\text{输入}",
    "\\text{witness}": "\\text{见证}",
    "\\text{rewritten witness}": "\\text{改写后的见证}",
    "\\text{width of edge }e": "\\text{边 }e\\text{ 的宽度}",
    "\\text{axis of }i": "i\\text{ 所在的轴}",
    "\\text{conjugate of }Z": "Z\\text{ 的共轭元}",
    "\\text{factor}": "\\text{因子}",
    "\\text{value of }f\\text{ on the seam}": "f\\text{ 在接缝上的值}"
}

LOCATORS = {
    "Theorem~1.1": "定理~1.1",
    "Ch.~V, (2.1)": "第~V~章，(2.1)",
    "p.~436": "第~436~页",
    "pp.~543--545": "第~543--545~页",
    "Theorem~C": "定理~C",
    "Theorem~1.4(i)": "定理~1.4(i)",
    "Theorem~3.1": "定理~3.1",
    "Section~2": "第~2~节",
    "Section~2.6": "第~2.6~节",
    "Introduction": "引言",
    "Definition~5.2": "定义~5.2",
    "Definition~11.2": "定义~11.2",
    "Theorem~5.13": "定理~5.13",
    "Theorem~12.3": "定理~12.3",
    "Definition~12.1": "定义~12.1",
    "Definition~11.7": "定义~11.7",
    "Definition~11.5": "定义~11.5",
    "Lemma~9.7": "引理~9.7",
    "Lemma~11.25": "引理~11.25",
    "Theorem~2.1": "定理~2.1",
    "Proposition~11.14": "命题~11.14",
    "Lemma~11.16": "引理~11.16",
    "Theorem~11.23": "定理~11.23",
    "Definition~11.6": "定义~11.6",
    "Proposition~11.17": "命题~11.17",
    "Lemma~11.19": "引理~11.19",
    "Lemma~6.4": "引理~6.4",
    "Lemma~13.4": "引理~13.4",
    "Lemma~5.1": "引理~5.1",
    "Proposition~11.18": "命题~11.18",
    "Theorem~2.2": "定理~2.2",
    "\\S4, p.~181": "\\S4，第~181~页",
    "\\S4, p.~9": "\\S4，第~9~页",
    "Corollary~11.20": "推论~11.20",
    "Definition~5.41 and the argument following it": "定义~5.41 及其后的论证",
    "Lemma~5.5": "引理~5.5",
    "Section~5": "第~5~节",
    "Chapter~I, Corollary~2.3": "第~I~章，推论~2.3",
    "Definition~55.2": "定义~55.2",
    "Lemma~55.3": "引理~55.3",
    "Lemma~3.4": "引理~3.4",
    "Lemma~11.21": "引理~11.21",
    "Theorem~5.2": "定理~5.2",
    "Definition~2.3": "定义~2.3",
    "p.~420": "第~420~页",
    "Theorem~3": "定理~3",
    "Section~1": "第~1~节",
    "Definition~2.1": "定义~2.1",
    "Definition~10.1": "定义~10.1",
    "Proposition~86.4": "命题~86.4",
    "Lemma~3.3": "引理~3.3",
    "Corollary~5.10": "推论~5.10",
    "Theorem~A": "定理~A",
    "\\S3.2": "\\S3.2",
    "Definitions~\\inConstruction{theorem}{1.1} and~\\inConstruction{theorem}{2.2}--\\inConstruction{theorem}{2.4}, Theorem~\\inConstruction{theorem}{2.8}": "定义~\\inConstruction{theorem}{1.1} 和~\\inConstruction{theorem}{2.2}--\\inConstruction{theorem}{2.4}，定理~\\inConstruction{theorem}{2.8}",
    "Definition~\\inConstruction{theorem}{2.5}": "定义~\\inConstruction{theorem}{2.5}",
    "Theorems~\\inConstruction{theorem}{53.1} and~\\inConstruction{theorem}{54.6}": "定理~\\inConstruction{theorem}{53.1} 和~\\inConstruction{theorem}{54.6}",
    "Proposition~\\inConstruction{theorem}{47.6} and Corollary~\\inConstruction{theorem}{56.1}": "命题~\\inConstruction{theorem}{47.6} 和推论~\\inConstruction{theorem}{56.1}",
    "Theorem~\\inConstruction{theorem}{54.6} and Corollary~\\inConstruction{theorem}{56.1}": "定理~\\inConstruction{theorem}{54.6} 和推论~\\inConstruction{theorem}{56.1}",
    "Lemma~7.41": "引理~7.41",
    "Proposition~3.43": "命题~3.43",
    "Proposition~\\inPeriods{theorem}{58.4}": "命题~\\inPeriods{theorem}{58.4}",
    "Proposition~\\inPeriods{theorem}{64.5}": "命题~\\inPeriods{theorem}{64.5}",
    "p.~291": "第~291~页",
    "Chapter~I, Theorem~4.10 and Corollary~4.15": "第~I~章，定理~4.10 和推论~4.15",
    "Sections~6.1.1--6.1.2": "第~6.1.1--6.1.2~节",
    "Sections~3.2 and~5.1": "第~3.2 和~5.1~节",
    "Theorem~\\inLFunctions{theorem}{26.3}": "定理~\\inLFunctions{theorem}{26.3}",
    "Theorem~\\inLFunctions{theorem}{8.1}": "定理~\\inLFunctions{theorem}{8.1}",
    "Propositions~47.4 and~47.9": "命题~47.4 和~47.9",
    "Proposition~47.9": "命题~47.9",
    "Definitions~1.1.1 and~1.1.3": "定义~1.1.1 和~1.1.3",
    "Theorem~16, pp.~533--534": "定理~16，第~533--534~页",
    "Definition~3.7 and (3.6)--(3.7)": "定义~3.7 和 (3.6)--(3.7)",
    "Section~7, p.~67": "第~7~节，第~67~页",
    "Lemma~12.10.6, Tag~02MS": "引理~12.10.6，标签~02MS",
    "Remark following Theorem~2, part~b": "定理~2 之后的注，第~b~项",
    "\\S1, pp.~51--52": "\\S1，第~51--52~页",
    "Definitions~9.1 and~9.2": "定义~9.1 和~9.2",
    "Definition~9.4": "定义~9.4",
    "Theorem~54.6": "定理~54.6",
    "Theorem~53.1": "定理~53.1",
    "Definitions~3.1 and~3.2": "定义~3.1 和~3.2",
    "Definition~3.14": "定义~3.14",
    "Lemma~3.15": "引理~3.15",
    "Definition~47.5": "定义~47.5",
    "Proposition~47.6": "命题~47.6",
    "Section~47": "第~47~节",
    "Proposition~47.4": "命题~47.4",
    "pp.~151--152": "第~151--152~页",
    "Theorem~1 and correction": "定理~1 及其勘误",
    "Theorem~4.2 and Lemma~4.3": "定理~4.2 和引理~4.3",
    "Equation~(1)": "式~(1)",
    "Example~3.13": "例~3.13",
    "v2, Theorem~1.1, (1.2)": "v2，定理~1.1，式 (1.2)",
    "p.~260, before (3)": "第~260~页，式 (3) 之前",
    "p.~37 and \\S1C, (1--17) and (1--18)": "第~37~页和 \\S1C，式 (1--17) 和 (1--18)",
    "Main theorem, p.~17": "主定理，第~17~页",
    "Definition~5.4 and Section~10.1": "定义~5.4 和第~10.1~节",
    "Theorem~10.4": "定理~10.4",
    "Proposition~10.9": "命题~10.9",
    "(7.1)": "(7.1)",
    "Definition~6.3": "定义~6.3",
    "Sections~10.1 and~11.1": "第~10.1 和~11.1~节",
    "Corollary~56.1": "推论~56.1",
    "Section~8.4": "第~8.4~节",
    "Definition~7.3(i)": "定义~7.3(i)",
    "Lemma~4.3": "引理~4.3",
    "Lemma~8.11": "引理~8.11",
    "Section~11.1": "第~11.1~节",
    "Lemma~11.9": "引理~11.9",
    "Theorem~13.17": "定理~13.17",
    "Lemma~13.18": "引理~13.18",
    "Proposition~B.2(8)": "命题~B.2(8)",
    "Chapter~II, Propositions~5--6": "第~II~章，命题~5--6",
    "p.~3 of the transcription": "转录本第~3~页",
    "Definitions~11.2, 11.5 and~11.7": "定义~11.2，11.5 和~11.7",
    "Section~11": "第~11~节",
    "p.~594 and (3.5.1), pp.~616--618": "第~594~页及式 (3.5.1)（第~616--618~页）",
    "Theorem~13.1": "定理~13.1",
    "Lemma~13.3": "引理~13.3",
    "Proposition~7.60": "命题~7.60",
    "Chapter~I, Corollary~2.3 and Theorem~4.10": "第~I~章，推论~2.3 和定理~4.10",
    "Chapter~I, Theorem~2.8": "第~I~章，定理~2.8",
    "Chapter~I, Theorem~5.1": "第~I~章，定理~5.1",
    "Theorem~2.2, (2.1) and the remarks following it": "定理~2.2、式 (2.1) 及其后的注",
    "Chapter~I, Lemma~5.4, p.~70": "第~I~章，引理~5.4，第~70~页",
    "Theorem~2.1, pp.~10--12 and Remark~2.4": "定理~2.1，第~10--12~页 和注~2.4",
    "Chapter~I, Lemma~5.3": "第~I~章，引理~5.3",
    "Chapter~I, Lemma~2.10": "第~I~章，引理~2.10",
    "Chapter~II, Proposition~2.9 and Remark~2.2(a)": "第~II~章，命题~2.9 和注~2.2(a)",
    "Chapter~I, Lemma~2.12": "第~I~章，引理~2.12",
    "Chapter~I, Lemma~5.4(a)": "第~I~章，引理~5.4(a)",
    "Chapter~I, Corollary~4.16 and notes to \\S4": "第~I~章，推论~4.16 及 \\S4 的注释",
    "Section~54": "第~54~节",
    "Theorem~2.1 and Remark~2.4": "定理~2.1 和注~2.4",
    "Theorem~4.9": "定理~4.9",
    "Theorem~8.31": "定理~8.31",
    "\\S\\S4.2--4.4": "\\S\\S4.2--4.4",
    "Proposition~54.9": "命题~54.9",
    "Lemma~15.3": "引理~15.3",
    "Theorem~55.4": "定理~55.4",
    "Proposition~55.1": "命题~55.1",
    "\\S2.1, pp.~215--216": "\\S2.1，第~215--216~页",
    "Definitions~52.3 and~52.10": "定义~52.3 和~52.10",
    "Corollary~54.13": "推论~54.13",
    "Definition~5.41": "定义~5.41",
    "Lemma 12.10.6": "引理~12.10.6",
    "Corollary~8.32": "推论~8.32",
    "\\S2.1, (8)--(9), p.~131": "\\S2.1，(8)--(9)，第~131~页",
    "Proposition~54.12": "命题~54.12",
    "Theorem~14.6": "定理~14.6",
    "Proposition~14.9": "命题~14.9",
    "Chapter~III, Propositions~1, 3(a), 8 and~9": "第~III~章，命题~1、3(a)、8 和~9",
    "Lemma~12.2": "引理~12.2",
    "Lemma~11.27": "引理~11.27",
    "Propositions~14.9 and~54.9": "命题~14.9 和~54.9",
    "pp.~70--72": "第~70--72~页",
    "\\S\\S4.2 and 13.2": "\\S\\S4.2 和~13.2",
    "\\S\\S1.2.2--1.2.3": "\\S\\S1.2.2--1.2.3",
    "Lemma~4.4.1": "引理~4.4.1",
    "\\S5": "\\S5",
    "Example~3.16": "例~3.16",
    "Theorem~3.2.2 and Corollary~3.2.3": "定理~3.2.2 和推论~3.2.3",
    "Lemma~3.4(iii)": "引理~3.4(iii)",
    "Theorem~3.7": "定理~3.7",
    "Chapter~IV, \\S3, Proposition~14 and \\S4, Proposition~18 and its corollary": "第~IV~章，\\S3 的命题~14 和 \\S4 的命题~18 及其推论",
    "Definition~9.2": "定义~9.2",
    "Definition~9.3": "定义~9.3",
    "(12.1)": "(12.1)",
    "Proposition~11.13": "命题~11.13",
    "Example~4.24": "例~4.24",
    "\\S\\S II.4.3--4": "\\S\\S II.4.3--4",
    "\\S4.2.2": "\\S4.2.2",
    "Proposition~4.4.8 and Section~6.3": "命题~4.4.8 和第~6.3~节",
    "Lemma~10.51.2": "引理~10.51.2",
    "Corollary~35.7": "推论~35.7",
    "Proposition~4.4.6": "命题~4.4.6",
    "\\S2, Lemma~1, p.~139": "\\S2，引理~1，第~139~页",
    "Lemma~8.4": "引理~8.4",
    "Lemma~10.6": "引理~10.6",
    "Chapter~I, Theorem~4.10(b),(c)": "第~I~章，定理~4.10(b)、(c)",
    "p.~155 and reference~3": "第~155~页和参考文献~3",
    "Chapter~I, Theorem~2.1": "第~I~章，定理~2.1",
    "Chapter~I, Theorem~4.10(c)": "第~I~章，定理~4.10(c)",
    "Chapter~I, Theorems~2.1 and~2.8": "第~I~章，定理~2.1 和~2.8",
    "Chapter~I, proof of Theorem~2.1": "第~I~章，定理~2.1 的证明",
    "Chapter~II, Proposition~2.9, p.~171": "第~II~章，命题~2.9，第~171~页",
    "Chapter~II, Remark~2.2(a)": "第~II~章，注~2.2(a)",
    "Sections~5 and~9": "第~5 和~9~节",
    "Lemmas~4.2 and~4.6": "引理~4.2 和~4.6",
    "Chapter~I, Lemma~6.1, Propositions~6.4--6.5 and Corollary~6.6": "第~I~章，引理~6.1，命题~6.4--6.5 和推论~6.6",
    "p.~600, proofs of Corollaries~30.1 and~1.8": "第~600~页，推论~30.1 和~1.8 的证明",
    "Corollary~30.1": "推论~30.1",
    "\\S1.10": "\\S1.10",
    "Proposition~6.7": "命题~6.7",
    "pp.~165--172": "第~165--172~页",
    "Theorem~10 and Lemma~18": "定理~10 和引理~18",
    "Lemma~11": "引理~11",
    "pp.~155--156": "第~155--156~页",
    "Proposition~6": "命题~6",
    "Lemma~1 and (25)": "引理~1 和 (25)",
    "Equations~(1.7)--(1.8)": "式~(1.7)--(1.8)",
    "Lemmas~12.25.1 and~12.25.3": "引理~12.25.1 和~12.25.3",
    "Theorem~4.1.2": "定理~4.1.2",
    "p.~1": "第~1~页",
    "(3.5.1)": "(3.5.1)",
    "Chapter~III, Equation~(2.15)": "第~III~章，式~(2.15)",
    "Theorem~3.3": "定理~3.3",
    "p.~222": "第~222~页",
    "pp.~361--362, (5)--(7) and the following paragraph": "第~361--362~页，式 (5)--(7) 及下一段",
    "\\S\\S3.2 and~3.5": "\\S\\S3.2 和~3.5",
    "p.~350": "第~350~页",
    "\\S3.7, p.~76": "\\S3.7，第~76~页",
    "p.~337": "第~337~页",
    "p.~76": "第~76~页",
    "pp.~33--34": "第~33--34~页",
    "Theorem~16": "定理~16",
    "(3.6)--(3.7)": "(3.6)--(3.7)",
    "\\S4, Lemmas~3--4": "\\S4，引理~3--4",
    "Theorem~1, pp.~1226--1227": "定理~1，第~1226--1227~页",
    "\\S3.2, p.~56": "\\S3.2，第~56~页",
    "\\S1.7.1, Theorem~1, p.~43": "\\S1.7.1，定理~1，第~43~页",
    "(3.5)--(3.7) and Lemma~12.1": "(3.5)--(3.7) 和引理~12.1",
    "Chapter~VI, Theorem~7.2": "第~VI~章，定理~7.2",
    "Section~13.6": "第~13.6~节",
    "Propositions~11.17 and~11.18": "命题~11.17 和~11.18",
    "Chapter~IV, \\S3, Proposition~14": "第~IV~章，\\S3，命题~14",
    "Chapter~IV, \\S4, Propositions~17--18": "第~IV~章，\\S4，命题~17--18",
    "Proposition~8.18, Definition~8.19 and p.~835": "命题~8.18，定义~8.19 和第~835~页",
    "author's version, Theorem~4.2, pp.~7--8": "作者版，定理~4.2，第~7--8~页",
    "Chapter~I, Proposition~4.4": "第~I~章，命题~4.4",
    "Chapter~I, Paragraph~1.11": "第~I~章，第~1.11~段",
    "Chapter~I, Theorem~1.1 and Paragraphs~1.10--1.11": "第~I~章，定理~1.1 和第~1.10--1.11~段",
    "Chapter~IV, Propositions~5.8--5.9": "第~IV~章，命题~5.8--5.9",
    "Chapter~IV, \\S4, Proposition~18 and its Corollary": "第~IV~章，\\S4 的命题~18 及其推论",
    "Chapter~IV, \\S2, Proposition~5 and \\S3": "第~IV~章，\\S2，命题~5 和 \\S3",
    "Chapter~IV, \\S1, Proposition~3, p.~63": "第~IV~章，\\S1，命题~3，第~63~页",
    "\\S1.1.1, p.~61": "\\S1.1.1，第~61~页"
}

CITE = re.compile(r"\\cite\[([^]]+)\](?=\{)")
EVENT = re.compile(
    r"\\begin\{(equation\*?|align\*?|gather\*?|multline\*?|alignat\*?|tikzpicture|tabular\*?|longtable)\}.*?\\end\{\1\}"
    r"|\\\[.*?\\\]|(?<!\\)\$.*?(?<!\\)\$|\\\(.*?\\\)"
    r"|\\Crefrange\{[^{}]*\}\{[^{}]*\}|\\hyperref\[[^]]+\]"
    r"|\\(?:ref|Cref|cref|eqref|label|pageref|cite)\*?(?:\[[^]]*\])?\{[^{}]+\}"
    r"|\\(?:addtocounter|setcounter)\{[^{}]+\}\{[^{}]+\}"
    r"|\\(?:stepcounter|refstepcounter|begin|end)\{[^}]+\}"
    r"|\\(?:inConstruction|inPeriods|inLFunctions|ixpair|href|hypertarget)\{[^{}]*\}\{[^{}]*\}"
    r"|\\(?:ixpage|ixhead|getpagerefnumber)\{[^{}]*\}"
    r"|\\(?:ixsubterm|ixterm|ixparent|hypertarget|phantomsection|footnotemark|footnotetext)\b"
    r"|\\(?:part|section|subsection|subsubsection|paragraph|caption|tableofcontents|qed|item|footnote|filbreak|par)\b",
    re.S,
)


def translate_markers(src):
    def locator(match):
        key = " ".join(match[1].split())
        if key not in LOCATORS:
            raise ValueError(f"Unreviewed reference locator in 0759: {key}")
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
    for source, pinned in LINKS.items():
        if pa.count(source) != 1 or pb.count(pinned) != 1:
            raise ValueError("0759 companion link or named destination rule changed")
        pa = pa.replace(source, pinned)
    for header in pa, pb:
        for declaration in (r"\author{OpenAI}", r"\date{}", r"\renewcommand{\thepart}{\Roman{part}}", RESERVE):
            if header.count(declaration) != 1:
                raise ValueError("0759 author, date, alias or numbering changed")
    if pb.count(r"\title{综合算术上同调 II\\与 Galois 上同调的比较}") != 1:
        raise ValueError("0759 title changed")
    for declaration in (r"\setcounter{tocdepth}{1}", r"\setcounter{secnumdepth}{3}",
                        r"\DeclareFontFamily{U}{rsfs}{\skewchar\font127}",
                        r"\DeclareFontShape{U}{rsfs}{m}{n}{<-6.5>rsfs5<6.5-8>rsfs7<8->rsfs10}{}",
                        r"\DeclareMathAlphabet{\mathscr}{U}{rsfs}{m}{n}"):
        if pb.count(declaration) != 1:
            raise ValueError("0759 math alphabet, contents or numbering changed")
    # ctexart places the field macros before the definition style.
    fields = "\n".join(r"\newcommand{\%s}{\mathbf %s}" % (c, c) for c in "RQZC")
    eq = r"\numberwithin{equation}{section}"
    style = r"\theoremstyle{definition}"
    if any(src.count(value) != 1 for src in (pa, pb) for value in (fields, eq, style)):
        raise ValueError("0759 field or equation declaration changed")
    pb = pb.replace(fields, "").replace(RESERVE, RESERVE + "\n" + fields)
    # The AMS contents layout and unused statement environments have no ctexart counterpart.
    for declaration in (r"\newcommand{\partnumberbox}[1]{\makebox[5.6em][l]{#1}}",
                        r"\newcommand{\sectionnumberbox}[1]{\makebox[2.3em][r]{#1}}",
                        r"\newcommand{\tocreferences}{\def\l@section{\@tocline{1}{7pt}{0pt}{}{}}}"):
        if pa.count(declaration) != 1:
            raise ValueError("0759 original contents declaration changed")
        pa = pa.replace(declaration, "")
    toc = r"\newcommand{\tocreferences}{\addvspace{6pt}}"
    if pb.count(toc) != 1:
        raise ValueError("0759 Chinese bibliography contents spacing changed")
    pb = pb.replace(toc, "")
    for name in ("claim", "convention", "construction", "notation", "assumption"):
        unused = r"\newtheorem{" + name + "}[theorem]{" + name.title() + "}"
        if pa.count(unused) != 1 or any(r"\begin{" + name + "}" in body for body in (a, b)):
            raise ValueError("0759 unexpected statement environment: " + name)
        pa = pa.replace(unused, "")
    alias = r"\newcommand{\zhrefname}[2]{\crefname{#1}{#2}{#2}\Crefname{#1}{#2}{#2}}"
    if pb.count(alias) != 1:
        raise ValueError("0759 Chinese cross-reference format changed")
    pb = pb.replace(alias, "")
    if a.count(WRAPPER) != 1 or b.count(r"\maketitle") != 1:
        raise ValueError("0759 title wrapper changed")
    a = a.replace(WRAPPER + "\n", "").replace(
        "\\pdfbookmark[1]{Title and abstract}{cover}\n",
        "\\pdfbookmark[1]{题名与摘要}{cover}\n\\maketitle\n")
    if not all(b.count(x) == 1 for x in (r"\pdfbookmark[1]{目录}{contentsmark}",
                                          r"\pdfbookmark[1]{题名与摘要}{cover}",
                                          r"\section{引言}\label{intro}")):
        raise ValueError("0759 front matter changed")
    # The English abstract precedes the title block in amsart; ctexart
    # puts the title first and starts the introduction on the next line.
    front = "\\end{abstract}\n\\section{引言}\\label{intro}"
    b = b.replace(front, front.replace("\n", "\n\n"))
    for en, zh in (("Companion papers", "配套论文"), ("Other references", "其他参考文献")):
        if b.count(r"\textit{" + zh + "}") != 1:
            raise ValueError("0759 bibliography heading changed")
        a = a.replace(r"\textit{" + en + "}", r"\textit{" + zh + "}")
    begin = r"\begin{thebibliography}"
    running = "\\markboth{术语索引}{术语索引}\n"
    guard = "\\par}\n\\nopagebreak[4]\n译名《"
    if b.count(running) != 1 or b.count(guard) != 9:
        raise ValueError("0759 index header or bibliography page break changed")
    b = b.replace(running, "").replace(guard, "\\par}\n译名《")
    index = r"\label{index:terms}"
    for marker, title, prefix in ((index, "术语索引", False), (begin, "参考文献", True)):
        command = r"\addcontentsline{toc}{section}{" + title + "}"
        pair = command + "\n\n" + marker if prefix else marker + "\n" + command
        if b.count(pair) != 1 or b.count(command) != 1:
            raise ValueError("0759 contents target missing: " + title)
        b = b.replace(pair, marker)
    a = translate_markers(a)
    figures = figure_tokens(a)
    if len(figures) != 20 or figures != figure_tokens(b):
        raise ValueError("0759 TikZ token mismatch")
    left, right = (s.split(begin, 1)[0] for s in (a, b))
    check_index(left, right)
    index_titles(right)
    if left.count(r"\S\ref{int:integral}") != 1 or right.count(r"第~\ref{int:integral}~节") != 1:
        raise ValueError("0759 section sign or target changed")
    ea, eb = map(event_rows, (left, right))
    if ea != eb:
        i = next((i for i, (x, y) in enumerate(zip(ea, eb), 1) if x != y),
                 min(len(ea), len(eb)) + 1)
        raise ValueError(f"0759 event mismatch in paragraph {i}")
    page = r"\newcommand{\ixpage}[1]{\hyperref[#1]{\pageref*{#1}}}"
    for source in (left, right):
        if source.count(page) != 1:
            raise ValueError("0759 index link macro changed")
        index_targets(source)
    a, b = (s.replace(page, r"\newcommand{\ixpage}[1]{}") for s in (a, b))
    b = verify_titles(a, b)
    return pa, a, pb, b


def index_titles(src):
    """Check all headings and terms, including the symbol-only A_inf term."""
    if src.count(r"\ixhead{A}") != 1:
        raise ValueError("0759 missing index start")
    body = src.split(r"\ixhead{A}")[1].split(r"\end{multicols}")[0]
    entries = re.findall(r"\\ix(parent|term|subterm)\{([^\n]*)", body)
    counts = [sum(k == tag for k, _ in entries) for tag in ("parent", "term", "subterm")]
    symbols = [v.split("}{", 1)[0] for k, v in entries if not re.search(r"[\u4e00-\u9fff]", v.split("}{", 1)[0])]
    if counts != [29, 168, 123] or symbols != [r"$A_{\mathrm{inf}}$"] or body.count(r"\ixhead{") != 21:
        raise ValueError("0759 missing Chinese index title")


def index_targets(src):
    index = src.split(r"\begin{multicols}")[-1].split(r"\end{multicols}")[0]
    labels = set(re.findall(r"\\label\{([^}]+)\}", src))
    pages = re.findall(r"\\ixpage\{([^}]+)\}", index)
    pairs = re.findall(r"\\ixpair\{([^}]+)\}\{([^}]+)\}", index)
    targets = set(pages) | {k for pair in pairs for k in pair}
    if len(pages) != 208 or len(pairs) != 83 or not targets <= labels:
        raise ValueError("0759 missing index page, pair or referenced label")
    return targets


def verify_titles(a, b):
    """Keep original bibliography and check both titles in compound entries."""
    pattern = r"(?m)^\\bibitem(?:\[[^]]*\])?\{([^}]+)\}"
    def refs(src):
        return re.split(pattern, src.split(r"\begin{thebibliography}")[1])[1:]
    en, zh = refs(a), refs(b)
    if len(en) != 192 or en[::2] != zh[::2]:
        raise ValueError("0759 bibliography keys changed")
    line = re.compile(r"(?m)^译名《([^》\n]+)》。(?:(载于|另见)《([^》\n]+)》。)?([^\n]*)$")
    def math(src):
        return [re.findall(r"\\[A-Za-z]+|\\.|[^\s]", m[0])
                for m in re.finditer(r"(?<!\\)\$.*?(?<!\\)\$|\\\(.*?\\\)", src, re.S)]
    for key, x, y in zip(en[::2], en[1::2], zh[1::2]):
        found = line.findall(y)
        if len(found) != 1 or line.sub("", y).split() != x.split():
            raise ValueError("0759 original bibliography altered: " + key)
        title, conjunction, work, note = found[0]
        kind = "载于" if key in ("pvBrown", "DeningerOrbits", "ringWitt", "KolES", "TateD") else ""
        if (kind != conjunction or not re.search(r"[\u4e00-\u9fff]", title)
                or (kind and not re.search(r"[\u4e00-\u9fff]", work))
                or math(title + " " + work) != math(x) or re.search(r"[\\$]", note)):
            raise ValueError("0759 Chinese title or title math changed: " + key)
    # The shared checker expects just the first title on its own line.
    return line.sub(lambda m: "译名《" + m[1] + "》。", b)
