#!/usr/bin/env python3
"""Full Chinese translation of manuscript015 root-owned TeX files."""
from pathlib import Path
ROOT=Path(__file__).resolve().parent
DST=ROOT/'translated/0015'
NOTICE='% 原稿遵循 Apache-2.0 许可；本文件已作完整中文翻译与排版修改，2026-11-16。\n'
files={}
files['main.tex']=r'''\documentclass[11pt,a4paper]{ctexart}
\usepackage[margin=20mm]{geometry}
\usepackage{amsmath,amssymb,amsthm,mathtools,amscd}
\usepackage{microtype}
\usepackage{graphicx,xcolor}
\renewcommand{\labelenumi}{\textup{(\roman{enumi})}}
\usepackage{hyperref}
\hypersetup{colorlinks=true,linkcolor=blue!45!black,citecolor=blue!45!black,
 urlcolor=blue!45!black,pdftitle={由模 ell Milnor K 理论重构函数域},
 pdfauthor={OpenAI}}
\newtheorem{theorem}{定理}[section]
\newtheorem{proposition}[theorem]{命题}
\newtheorem{lemma}[theorem]{引理}
\newtheorem{corollary}[theorem]{推论}
\theoremstyle{definition}
\newtheorem{definition}[theorem]{定义}
\newtheorem{example}[theorem]{例}
\theoremstyle{remark}
\newtheorem{remark}[theorem]{注}
\renewcommand{\proofname}{证明}
\numberwithin{equation}{section}
\newcommand{\F}{\mathbb F}
\newcommand{\Z}{\mathbb Z}
\newcommand{\Q}{\mathbb Q}
\newcommand{\Pj}{\mathbb P}
\DeclareMathOperator{\Hom}{Hom}
\DeclareMathOperator{\Aut}{Aut}
\DeclareMathOperator{\Isom}{Isom}
\DeclareMathOperator{\trdeg}{trdeg}
\DeclareMathOperator{\rrank}{rrank}
\DeclareMathOperator{\ord}{ord}
\DeclareMathOperator{\Pic}{Pic}
\DeclareMathOperator{\Spec}{Spec}
\DeclareMathOperator{\PGL}{PGL}
\DeclareMathOperator{\Aff}{Aff}
\DeclareMathOperator{\Gal}{Gal}
\DeclareMathOperator{\Frob}{Frob}
\DeclareMathOperator{\im}{im}
\DeclareMathOperator{\Span}{span}
\DeclareMathOperator{\charac}{char}
\DeclareMathOperator{\supp}{supp}
\title{由模\texorpdfstring{$\ell$}{ell} Milnor \texorpdfstring{$K$}{K}理论\texorpdfstring{\\}{ }
重构函数域}
\author{OpenAI}
\date{原稿：2026 年 10 月 5 日\\中文译稿：2026 年 11 月 16 日}
\begin{document}
\maketitle
\begin{abstract}
我们证明了一个模$\ell$的 Bogomolov--Pop 重构定理，适用于任意特征不同于$\ell$的代数闭域上、超越次数至少为二的函数域。
群$K^{\mathrm M}_1/\ell$和$K^{\mathrm M}_2/\ell$连同其完整的双线性乘积，决定了完美闭包及其常数域。
这些数据的每个相容同构，在相差$\F_\ell^\times$中的单个标量的意义下，均由一个域同构诱导；正特征时，域同构仅存在 Frobenius 歧义。
\end{abstract}
\input{translation_note}
\setcounter{tocdepth}{1}
\tableofcontents
\clearpage
\input{sections/01-introduction}
\input{sections/02-local}
\input{sections/03-residual-curves}
\input{sections/04-support}
\input{sections/05-curve-fields}
\input{sections/06-good-functions}
\input{sections/07-field}
\input{sections/08-compatibility}
\input{references}
\end{document}
'''
files['sections/01-introduction.tex']=r'''\section{引言}\label{sec:introduction}

双有理远阿贝尔几何研究能够从函数域的 Galois 理论不变量中恢复多少域的信息。
在 Bogomolov 纲领中，常数域代数闭，而所用的不变量远小于整个绝对 Galois 群。
本文证明了由模一个素数后的前两个 Milnor $K$群及其乘法进行重构的断言。
结果包括同构层面的陈述：它刻画了每个相容线性同构，以及诱导该同构的域同构所具有的歧义。

\subsection{重构定理}

固定一个素数$\ell$，并置$\Lambda=\F_\ell$。
对于特征不同于$\ell$的域$F$，置
\[
 V_F=F^\times/(F^\times)^\ell,
 \qquad
 R_F=\Span_\Lambda\{[x]\otimes[1-x]:x\in F\setminus\{0,1\}\}.
\]
我们将$V_F$写成加法形式，因此$[xy]=[x]+[y]$。令
\[
 W_F=(V_F\otimes_\Lambda V_F)/R_F,
 \qquad m_F:V_F\otimes_\Lambda V_F\longrightarrow W_F.
\]
于是$V_F=K^{\mathrm M}_1(F)/\ell$且$W_F=K^{\mathrm M}_2(F)/\ell$，其中$m_F$为 Milnor 乘积。
称一个$\Lambda$线性同构$\Theta:V_K\to V_L$是\emph{相容的}，如果
\[
 (\Theta\otimes\Theta)(R_K)=R_L.
\]
等价地，存在唯一的线性同构$\Theta_2:W_K\to W_L$使乘积相互对应。
用$\Isom_{\mathrm M}(V_K,V_L)$表示相容同构的集合。
乘以$a\in\Lambda^\times$在此集合上给出一个作用；此时诱导的二次部分映射相应地乘以$a^2$。

设$K/k$和$L/l$是代数闭域的有限生成扩张。
用$F^i$表示域$F$的完美闭包：特征零时它等于$F$，特征$p>0$时它等于$\bigcup_{r\ge0}F^{1/p^r}$。
用$\Isom^i(K,L)$表示满足$\alpha(k)=l$的域同构$\alpha:K^i\to L^i$的集合。
在正特征情形，将两个这样的同构视为相同，当且仅当它们相差后复合$\Frob_L^n$，其中$n\in\Z$且$\Frob_L(z)=z^p$。
将所得集合记为$\Isom^i_{\mathrm F}(K,L)$；特征零时不取商，而特征不同时此集合为空。

纯不可分扩张在$V$和$W$上诱导典范同构。
事实上，对于指数至多为$r$的扩张，包含映射与$p^r$次幂同态的复合，在每个域上都是$p^r$次幂映射。
在一次和二次 Milnor 群上，这一复合分别是乘以$p^r$和$p^{2r}$，两者模$\ell$都可逆。
取并即证明了完美闭包的情形。
因此$\alpha$诱导一个相容映射$\alpha_1:V_K\to V_L$，而后复合$\Frob_L^n$使此映射乘以$\Lambda^\times$中的$p^n$。
从而存在典范映射
\begin{equation}\label{eq:main-map}
 \Isom^i_{\mathrm F}(K,L)\longrightarrow
 \Isom_{\mathrm M}(V_K,V_L)/\Lambda^\times.
\end{equation}

\begin{theorem}\label{thm:main}
设$\ell$为任意素数。
设$K/k$和$L/l$为任意代数闭域的有限生成扩张，且$\charac k,\charac l\ne\ell$以及$\trdeg(K/k),\trdeg(L/l)\ge2$。
则\eqref{eq:main-map}为双射。
特别地，相容同构$V_K\to V_L$的存在迫使两者的特征及相对超越次数相等。
\end{theorem}

这一陈述只涉及两个向量空间及其双线性乘积。
证明从这份数据中恢复重构所需的赋值和有理子域的像。
其中标量是$\F_\ell^\times$中的一个全局元素；当$\ell=2$时，这一歧义是平凡的。

\subsection{历史背景}

Bogomolov 提出，从交换子均为中心元的 pro-$\ell$商重构代数闭常数域上的高维函数域\cite{Bogomolov1991}。
Bogomolov 和 Tschinkel 对有限域的代数闭包上的曲面证明了重构\cite{BT2008}，随后又对同样常数域上的高维函数域证明了重构\cite{BT2011}。
Pop 独立完成了这一常数域情形的重构\cite{PopBI2012}。
这些结果表明，Galois 群的一小部分能够保留恢复域所需的几何信息。
对于更一般的代数闭常数域，Pop 还在相对超越次数大于二时，从附带除子惯性数据的 pro-$\ell$数据得到了重构\cite[定理~1.1]{Pop2018}。

有限系数问题要求对全局重构作进一步控制。
Topaz 证明了一个 Milnor 理论的同构定理：当相对超越次数至少为五，并且给定一次和二次模$\ell$群及其乘积，同时还给定所有有理子群时，重构成立\cite[定理~B]{Topaz2016}。
这些子群是相对代数闭的单变量有理子域的乘法群的像。
定理~\ref{thm:main}从乘积本身得到所需的有理子域，且其中的点值论证适用于每个至少为二的相对维数。

代数相关性提供了另一条从乘法不变量到域结构的途径。
Bogomolov 和 Tschinkel 在特征零情形使用了模去无限可除元素后的 Milnor $K$理论\cite{BT2009}。
Cadoret 和 Pirutka 从模去常数后的乘法商群及代数相关性，重构了完美常数域上的正则函数域，并导出了对整系数 Milnor $K$理论的应用\cite{CadoretPirutka2021}。
Topaz 后来在绝对超越次数至少为五时，证明了由有理系数 Milnor $K$理论进行的重构\cite{Topaz2022}。
这些结果阐明了代数相关性的作用，但所用不变量不同于本文考虑的单一素数数据。

我们的局部输入是\cite[第~2~节]{Topaz2020}中记载的交错对赋值理论，以及 Pop 关于极小化惯性的稠密性定理\cite{Pop2015}。
下文将陈述所用的精确形式。
有界支集与关联方法改编自\cite[第~4--6~节]{InternalBP}。
本文给出有限系数的有界支集与关联论证的证明。
支集估计也有一个先例，即 Bogomolov 和 Tschinkel 的有界亏格曲线截面与 Hurwitz 论证\cite[第~6~节，命题~6.1]{BT2011}。
本证明不以任何 pro-$\ell$域重构定理为前提。

\subsection{证明及其主要组成部分}

论证从相容映射$\Theta$及其在紧特征标空间$A_F=\Hom(F^\times,\Lambda)$上的对偶映射开始。
若对每个$x\ne0,1$都有$f(x)g(1-x)=f(1-x)g(x)$，则称两个特征标$f,g$构成一个\emph{交错对}。
此条件可从 Milnor 乘积中识别，因而被$\Theta$保持。
已有的局部理论将交错子空间转化为赋值。
第~\ref{sec:local}~节利用这一理论恢复超越次数、拟除子赋值的惯性空间和分解空间，以及它们的迭代剩余域的特征标空间。
这些赋值在常数上的作用可以是非平凡的；因此，即使原域的特征为零，其剩余常数域也可能具有正特征。

下一项任务是恢复曲线子域，即相对代数闭、在$k$上的超越次数为一的中间域$k\subset E\subset K$。
单个模$\ell$类只记录模$\ell$的阶，因此当除子的重数被$\ell$整除时，该除子可能消失。
我们通过转到剩余曲线来控制这种信息损失。
第~\ref{sec:residual-curves}~节利用 Pop 的稠密性定理，识别常数域为有限域代数闭包的剩余曲线及其全部点处阶直线。
随后，第~\ref{sec:support}~节对$V_L$中任意有限个线性无关类构造一条亏格有界的剩余曲线。
此构造保持线性无关性，并将$L$的一个固定射影模型上的每个支集次数，实现为剩余曲线上非零点处阶的个数。
对于每个非常数$t\in K$，对其束中的五个固定成员应用 Riemann--Hurwitz 公式，可在该模型上对每个类$\Theta([t-a])$（$a\in k$）的除子支集总次数给出界。

对于曲线子域$E$，选取$t\in E\setminus k$。
类$\Theta([t-a])$的支集中的素除子组成一个次数有界的无限集合，因此属于一个有限型族。
赋值对应表明：对$\Theta(V_E)$中的每个类，除有限多个这样的除子外，它沿其余所有这些除子的剩余都是$\ell$次幂。
第~\ref{sec:curve-fields}~节研究由一个点及一个包含该点的除子所组成的点对的关联簇。
将其参数空间限制到一条曲线，会产生$L$的一个有限扩张，该扩张包含这条曲线的函数域。
转到这一扩张后，各类都来自这个单变量参数域。
随后，论证将它们下降到曲线子域$P\subset L$，并证明$\Theta(V_E)=V_P$。

其中两个特点对有限系数尤其有用。
同一条参数曲线对每个类都适用。
对于每个类，对参数空间作一次有限变换后，正规性使一个代表元在泛点处的$\ell$次方根，能够延拓到该代表元为单位的光滑部分。
这样就避免了对常数域的基数作任何限制。
此外，关联域是$L$与参数域的合成域。
这一恒等式允许进行精确下降，保留了范数在模$\ell$时可能湮灭的信息。

曲线子域建立对应后，第~\ref{sec:good-functions}~节识别在常数上平凡的真除子，以及一个足够大的有理子域族，在这些子域上每个点都能被检测到。
光滑点处两个局部参数的商给出这样一个子域。
这些商生成函数域，而且此构造在维数为二时就已适用。
匹配它们的点处阶直线，便得到相应射影直线的点之间的双射。

第~\ref{sec:field}~节由这些有理函数的同时取值恢复域运算。
在光滑点处作爆破，可以同时检测一个有限元组的所有坐标。
加法三元组为传送后的加法法则给出有理表达式；在特征$p$时，允许取$p$幂次方根。
这些表达式的单变量切片使所有点双射在有限集合之外，与同一个常数域同构一致。
一个有理函数恒等式消除了这些切片中的有限例外集合所造成的表面自由度。
所得对应保持所选生成元之间的每个代数关系，从而给出完美域的同构。

最后，第~\ref{sec:compatibility}~节证明此同构在相差一个标量的意义下诱导原映射，并证明以标量方式作用的域自同构必为 Frobenius 幂。
整个论证中，pro-$\ell$稠密性输入均针对单个域。
给定的模$\ell$同构从未被提升为 pro-$\ell$同构。

\subsection{约定}

函数域$F/\kappa$指有限生成的域扩张。
其常数域$\kappa$将是代数闭的。
曲线指一维几何整簇，其函数域在代数闭常数域上具有唯一的光滑射影模型。
若一个域扩张可分，且基域在其中相对代数闭，则称该扩张为正则的。
除非特别指定为概形点，代数闭域上的簇的点均指有理点。
“对一般的点”这一说法，指在某个稠密 Zariski 开子集上成立。
对于特征为$\ell$的剩余域，我们仍将$V_F=F^\times/(F^\times)^\ell$用作乘法商群，而不赋予其 Galois 上同调解释。
'''
files['sections/08-compatibility.tex']=r'''\section{相容性与唯一性}\label{sec:compatibility}

定理~\ref{thm:field-isomorphism}给出一个完美域同构，将每个良好有理子域的完美闭包映到它在$\Theta$下对应的子域的完美闭包。
我们必须证明，它在所有乘法类上的作用，在相差单个标量的意义下等于$\Theta$。
随后我们将确定哪些域自同构以标量方式作用。

\subsection{由有理子域区分除子}

对于一个真素除子$v$和一个良好有理子域$E\subset K$，考虑限制映射$D_v\to A_E$。
这里它的秩指其像作为$\Lambda$向量空间的维数。

\begin{lemma}\label{lem:restriction-rank}
设$v$为$K/k$的真素除子，$E\subset K$为曲线子域。
限制$v|_E$平凡，当且仅当$D_v\to A_E$的像为无限维。
若$v|_E$非平凡，则此像的维数至多为一。
\end{lemma}

\begin{proof}
若$v|_E$平凡，则约化将$E$嵌入$Kv$。
由引理~\ref{lem:kummer-kernel}，映射$V_E\to V_{Kv}$的核是有限维的，而$V_E$是无限维的。
取对偶并利用引理~\ref{lem:residue-duality}，可知$D_v$限制到$A_E$后的像为无限维。

否则，$v|_E$是$E/k$的光滑射影曲线上某个点$x$处的阶的正倍数。
若$f$在该点为单位，则其剩余为某个$c\in k^\times$，且$f/c$是$K$中的主$v$单位。
因此，$D_v$中的每个特征标都将$f$映为零。
它在$E$上的限制经由$v|_E$的值群分解，而该值群是循环群。
故像的维数至多为一。
此论证使用的是分解特征标；即使分歧重数被$\ell$整除，它仍然成立。
\end{proof}

\begin{lemma}\label{lem:separate-divisors}
对于$K/k$的不同真素除子$v_1,v_2$，存在良好有理子域$E\subset K$，使$v_1|_E$平凡而$v_2|_E$非平凡。
\end{lemma}

\begin{proof}
选取一个正规射影模型$X$，使两个赋值在其上都有余维一的中心$D_1,D_2$。
我们回顾为何能够这样选取。
对于每个赋值，剩余域的一个超越基的提升与一个一致化参数一起，定义了一个有理子域，且$K$在其上有限。
对该子域的适当射影模型作正规化，即可将此赋值实现为素除子。
一个同时支配这两个模型的公共正规射影模型仍保有余维一的中心：每个新中心的剩余域都包含旧中心的剩余域，后者在$k$上的超越次数为$d-1$。

选取$D_1\setminus D_2$中两个不同的闭点$P,Q$，以及$X\setminus(D_1\cup D_2)$中的一个光滑闭点$R$。
第一个选取是可行的，因为$d\ge2$。
存在一个包含这些点且与$D_2$相交的仿射开集；将其坐标环记为$A$，并令$\mathfrak p_2$为$D_2$在其中的素理想。
在$R$处选取两个线性无关的余切向量。
对$\mathfrak p_2,\mathfrak m_P,\mathfrak m_Q,\mathfrak m_R^2$应用中国剩余定理，得到$a,b\in A$，满足
\[
\begin{array}{c|ccc}
 & D_2 & P & Q\\ \hline
 a &0&0&1\\
 b &1&1&1
\end{array}
\]
并且在$R$处取值为零，一阶项为所指定的两个线性无关的余切向量。
这些理想两两互素，因此各项指定彼此独立。
由引理~\ref{lem:good-functions}，$t=a/b$是良好函数。
它在$D_1$上的剩余不是常数，因为它在$P,Q$处取不同的值；而它沿$D_2$的值为正。
因此$v_1$在$k(t)$上平凡，而$v_2$在该域上非平凡。
\end{proof}

\subsection{标量是全局的}

\begin{proposition}\label{prop:global-scalar}
设$\Psi:V_K\to V_K$为相容的$\Lambda$线性自同构。
若对每个良好有理子域$E\subset K$都有$\Psi(V_E)=V_E$，则存在一个$a\in\Lambda^\times$使$\Psi=a\,\mathrm{id}$。
\end{proposition}

\begin{proof}
由命题~\ref{prop:true-divisors}，$\Psi^*$置换真素除子对应的各对空间$I_v\subset D_v$。
由于$\Psi$固定每个$V_E$，它保持$D_v$限制到$A_E$时的秩。
因此，由引理~\ref{lem:restriction-rank}和引理~\ref{lem:separate-divisors}，这一真除子的置换必为恒等置换。

固定一个良好有理子域$E$。
$A_E$中的每条点直线都是某个$I_v$的非零限制。
因此，$A_E$上诱导的对偶自同构$\Psi_E^*=(\Psi|_{V_E})^*$固定每条点直线。
写成
\[
 \Psi_E^*(\ord_x)=a_x\ord_x,\qquad a_x\in\Lambda^\times,
 \quad x\in C_E(k),
\]
其中$C_E$表示$E$的光滑射影模型。
这些阶特征标之和为零，且由引理~\ref{lem:curve-orders}，其系数组成的族恰以对角子空间为核。
连续性允许对这一和应用$\Psi_E^*$，故所有$a_x$都等于同一个标量$a_E$。
由于$E$是有理的，其点处阶分离$V_E$中的元素，从而$\Psi|_{V_E}=a_E\,\mathrm{id}$。

设$E=k(t)$和$F=k(s)$为任意两个良好有理子域。
在一个公共模型的光滑开集上，$t,s$都是正则函数，且二者的微分都非零。
在该开集的一个闭点处作爆破。
其例外除子$v$满足
\[
 \ord_v(t-t(P))=\ord_v(s-s(P))=1.
\]
因此，惯性直线$I_v$在$A_E$和$A_F$中都非零地限制为一条点直线。
$\Psi^*$在$I_v$上作用的标量必须同时为$a_E$和$a_F$。
所有这些标量都相同。
由引理~\ref{lem:good-functions}，良好函数的类张成$V_K$，命题得证。
\end{proof}

将此命题应用于$\Psi=\alpha_1^{-1}\Theta$，其中$\alpha:K^i\to L^i$由定理~\ref{thm:field-isomorphism}给出。
取完美闭包时的典范识别与 Milnor 乘法相容。
此外，$\alpha(E^i)$是与$E$匹配的良好子域的完美闭包，因此$\Psi$固定每个这样的$E$所对应的$V_E$。
从而，对单个$a\in\Lambda^\times$有$\Theta=a\alpha_1$。

\subsection{模 Frobenius 的唯一性}

\begin{proposition}\label{prop:uniqueness}
设$\beta:K^i\to K^i$为保持$k$的域自同构，且它在$V_K$上的作用为标量。
则$\beta$在特征零时为恒等映射，在正特征时为 Frobenius 的整数次幂。
\end{proposition}

\begin{proof}
设$E=k(t)$为良好有理子域。
它的完美闭包在$K^i$中相对代数闭：若一个元素在$E^i$上代数，则取足够高的 Frobenius 幂后，可在$K$中得到一个在$E$上代数的元素，而相对代数闭性又使该元素属于$E$。
同样的论证适用于$\beta(E^i)$。
通过取足够高的幂，选取$\beta(E^i)\cap K$中的一个非常数元素，并令$P$为它所生成的有理域在$K$中的相对代数闭包。
由$\beta(E^i)$的相对代数闭性，得到$P^i\subset\beta(E^i)$。
反过来，$\beta(E^i)$中的每个元素都在这一有理域上代数；取足够高的幂后，该元素落入$P$。
因此$\beta(E^i)=P^i$。
由于$\beta_1$为标量，在$V_K$内有$V_P=V_E$。
引理~\ref{lem:curve-intersection}迫使$P=E$。

由此可知，$\beta(t)=h(t)$，其中$h$是一个完美有理函数，并且在取完美闭包的意义下，它在$k$上生成$k(t)^i$。
这意味着$h$属于第~\ref{sec:field}~节中由射影变换和 Frobenius 幂组成的群$\mathcal H_k$。
事实上，取足够高的幂后，其可分次数必须为一；更大的可分次数不可能在取完美闭包时消失。
在特征零情形，这只意味着$h$为射影线性变换。

记$\rho=\beta|_k$。
对于任意两个不同的点$a,b\in\Pj^1(k)$，选取一个除子为$[a]-[b]$的有理函数$f_{a,b}(t)$。
$\beta_1([f_{a,b}])$的点处阶向量的支集恰好为
\[
 h^{-1}(\rho(a)),\qquad h^{-1}(\rho(b)).
\]
这里$\rho$固定无穷远点。
对于 Frobenius 的负整数次幂，阶向量通过取足够高的幂来解释；乘以$p$的幂在$\Lambda$中可逆。
因此，上述两个坐标的阶都非零。
在$V_E$上以标量方式作用，意味着置换$h^{-1}\rho$固定每个由两个不同点组成的无序对。
在一个至少有三个点的集合上，这迫使每个点都固定：只需取固定点对$\{a,b\}$与$\{a,c\}$的交。
因此，$h$与$\rho$在所有点上相同。

特别地，$h$固定$0,1,\infty$。
$\mathcal H_k$中具有这三个不动点的元素，是纯粹的 Frobenius 幂；特征零时则为恒等映射。
在正特征情形，其指数由$\rho$决定，因而对每个良好函数$t$都相同。
不同的 Frobenius 幂在无限代数闭域$k$上的作用不同：若两个幂相等，就会迫使每个元素都满足某个$n>0$所对应的$X^{p^n}-X=0$。
良好函数生成$K$，因此$\beta$在$K$上为同一个 Frobenius 幂，进而在其完美闭包上也是如此。
\end{proof}

\begin{proof}[定理~\ref{thm:main}的证明]
由命题~\ref{prop:local-dimension}，相容映射$\Theta$给出相等的超越次数。
定理~\ref{thm:field-isomorphism}产生一个保持常数域的域同构$\alpha:K^i\to L^i$；特别地，两者的特征相同。
命题~\ref{prop:global-scalar}表明$\Theta$与$\alpha_1$相差单个标量，由此证明所述映射的满射性。
若两个域同构模标量后具有相同的像，则它们的商满足命题~\ref{prop:uniqueness}的条件，由此证明模 Frobenius 后的单射性。
反过来，每个 Frobenius 整数次幂在$V_L$上都按相应的非零标量作用。
因此，该映射是良定义的双射，其等价关系恰为所述的等价关系。
\end{proof}
'''
files['translation_note.tex']=r'''\noindent\textbf{译者说明。}本篇为固定目录中的第 015 篇，依据 OpenAI math 仓库的固定版本原稿及同版本 \LaTeX{} 源文件翻译；源提交为 \texttt{4eaee87548250b2682affda7d05d947c05554bae}。正文与全部证明完整译入；参考文献保留原题及出版信息，并附中文题名。译稿保留原稿的数学结论和论证表述；翻译、转录与排版核对不构成对原稿数学结论的独立验证。原文采用 Apache-2.0 许可，许可全文随可编辑稿提供。
\par\medskip
'''
for rel,content in files.items():
    p=DST/rel;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(NOTICE+content)
print('Wrote complete translations: '+', '.join(files))
