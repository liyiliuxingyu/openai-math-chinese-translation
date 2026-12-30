# 综合算术上同调 I. 构造与 Riemann–Roch 定理

OpenAI，2026 年 12 月 25 日版。日期据[上游说明](../../original/0758/README.md)。题名页保留原文的空日期。英文 441 页，中文 402 页。

[中文 PDF](../../output/758_zh.pdf) · [中文 LaTeX 源码](main.tex) · [英文 PDF](../../original/0758/paper.pdf) · [英文 LaTeX 源码](../../original/0758/build/main.tex) · [校读记录](../../qa/0758/notes.md)

## 原稿说明中两段简介的中译

在两条算术轴上，截面复形的 Euler 示性数等于调整后的两个极点宽度之积减去一个以 Artin 零点为指标的平方和。当一个宽度为零时，只有 $H^1$ 可能有贡献，因此它的长度等于该平方和。本文在无须预先知道零点的情况下指定检验除子，并说明如何由它们的上同调恢复每个零点及其重数。

证明用到了 [Artin 零点处的正插值](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Artin-holomorphy-and-positive-interpolation-December-25-2026/paper.pdf)。在[与 Galois 上同调的比较](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-II-Comparison-to-Galois-cohomology-December-25-2026/paper.pdf)一文中，借助有限系数截面可恢复从整体 Galois 上同调到局部 Galois 上同调的映射。

以上为原作者的陈述。译库对本篇做了译文、结构、版面和有限算例核对，未独立验证一般数学结论。

## 编译与核对

中英文主文件各自含有参考文献和绘图源码。原稿使用 pdfLaTeX，依赖 TeX Live 的 pdfx 包中的 glyphtounicode-cmr.tex。原始构建和引用方法见[英文说明](../../original/0758/README.md#citation)。

在本目录用 TeX Live 2026 连续运行四次以下命令。中文按 ctexart 默认字体配置排版，其他平台采用的中文字体可能改变分页。仓库 PDF 在 Windows 上生成。

~~~sh
xelatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
~~~

在中文翻译仓库根目录运行以下命令。下载单篇包后，也可在解压目录将最后一条命令中的脚本路径改为 qa/0758/recheck.py 运行。

~~~sh
python tools/structure.py paper_updates/original/0758/build paper_updates/translated/0758
python paper_updates/verify.py
python -X utf8 -I -B paper_updates/qa/0758/recheck.py
~~~

[复算程序](../../qa/0758/recheck.py)只需 Python 标准库，离线检验有限算例。结果见[逐项输出](../../qa/0758/finite-checks.txt)。

指向同系列第 757 篇定理 1.1 的两处链接固定到上游同一提交的 PDF。若阅读器不支持具名目标，可按[落点表](../../qa/0758/links.json)直接读英文原稿第 1 页。
