# Artin 全纯性与正插值

OpenAI，2026 年 12 月 25 日版。版本日期据[上游说明](../../original/0757/README.md)。原文的题名页没有标注日期，译本保留空日期。英文 34 页，中文 34 页。

## 论文说明

设给定有理数域上的一个有限 Galois 扩张，群为 $G$。任取一个定义在 $\mathbb R\times G$ 上的实值紧支集光滑函数，以及一条闭半直线 $I$。本文构造一个非负光滑函数来替代原函数，所构造函数的支集包含在 $I\times G$ 中。在每个不可约表示的完备 Artin $L$ 函数的每个 $m$ 重零点处，两个函数在该表示下的 Fourier 矩阵直至 $m-1$ 阶的各阶导数（含函数值）都相同。还可以指定所构造函数及其所有导数的指数衰减率。

本文也对一切数域上的有限像表示给出了 Artin 全纯性和 Riemann 假设的另一种证明。[Riemann–Roch 一文](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/paper.pdf)应用这一插值定理，由上同调群的长度恢复 Artin 零点。

上面两段译自原稿目录的说明。文中结论由原作者提出。校对范围见[校读记录](../../qa/0757/notes.md)。

## 文件与编译

[中文 PDF](../../output/757_zh.pdf) · [中文 LaTeX 源码](main.tex) · [英文 PDF](../../original/0757/paper.pdf) · [英文 LaTeX 源码](../../original/0757/build/main.tex)

中英文各自的 main.tex 都包含全文、TikZ 图和参考文献。英文原稿在 build 目录使用 pdfLaTeX 和 latexmk 编译，需要 TeX Live 中 pdfx 包所带的 glyphtounicode-cmr.tex。英文引用格式和构建命令见[原稿说明](../../original/0757/README.md#citation)。

译稿沿用 `ctexart` 默认的中文字体设置。随附 PDF 在 Windows 上用 XeLaTeX 编译，嵌入宋体（SimSun）、黑体（SimHei）和楷体（KaiTi）。在其他系统上，默认字体和分页可能不同。

在本目录的工作副本中用 TeX Live 2026 连续运行四次下列命令。

~~~sh
xelatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
~~~

排版前后均可从中文仓库根目录核对下列项目。第三条单独复算两处有限样例。

~~~sh
python tools/structure.py paper_updates/original/0757/build paper_updates/translated/0757
python paper_updates/verify.py
python -X utf8 -I -B paper_updates/qa/0757/recheck.py
~~~

同系列第 758 篇的七个跳转指向固定提交中的英文 PDF，精确落点取决于阅读器对 PDF 具名目标的支持。若阅读器只打开首页，可按[落点表](../../qa/0757/links.json)中的页码定位。
