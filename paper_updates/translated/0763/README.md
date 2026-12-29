# 数域上阿贝尔簇的 Birch–Swinnerton-Dyer 猜想

OpenAI，2026 年 12 月 25 日版。日期据[上游说明](../../original/0763/README.md)。题名页保留原文的空日期。英文 99 页，中文 94 页。

[中文 PDF](../../output/763_zh.pdf) · [中文 LaTeX 源码](main.tex) · [英文 PDF](../../original/0763/paper.pdf) · [英文 LaTeX 源码](../../original/0763/build/main.tex) · [校读记录](../../qa/0763/notes.md)

## 原稿说明中两段简介的中译

对数域 $K$ 上的每个阿贝尔簇 $A$，$L(A/K,s)$ 在 $1$ 处的阶等于 $A(K)$ 的秩 $r$，且 $L^{(r)}(A/K,1)/r!$ 由 Birch–Swinnerton-Dyer 公式给出。定理 1.1 将 $L(A/K,s)/(s-1)^r$ 单值全纯地延拓到半平面 $\Re s>1$ 与以 $1$ 为中心的一个圆盘的并集上，且延拓后处处不为零。一般情形下，全局亚纯延拓和函数方程仍是未解决的问题。

[体积计算](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-IV-L-functions-of-abelian-varieties-December-25-2026/paper.pdf)给出阶和首项系数的绝对值。Frobenius 迹的和中的抵消给出 Euler 乘积的一个全纯对数，它在 $(1,\infty)$ 上取实值，从而确定符号。证明使用了较早的 [Tate–Shafarevich 群有限性定理](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026/paper.pdf)。

以上为原作者的陈述。译库对本篇做了译文、结构、版面和有限算例核对，未独立验证一般数学结论。

## 编译与核对

中英文主文件各自含有参考文献和绘图源码。原稿使用 pdfLaTeX，依赖 TeX Live 的 pdfx 包中的 glyphtounicode-cmr.tex。原始构建和引用方法见[英文说明](../../original/0763/README.md#citation)。

在本目录用 TeX Live 2026 连续运行四次以下命令。中文按 ctexart 默认字体配置排版，其他平台采用的中文字体可能改变分页。仓库 PDF 在 Windows 上生成。

~~~sh
xelatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
~~~

在中文翻译仓库根目录运行以下命令。最后一条使用 Python 标准库，在单篇包的根目录也可将路径改为 qa/0763/recheck.py 运行。

~~~sh
python tools/structure.py paper_updates/original/0763/build paper_updates/translated/0763
python paper_updates/verify.py
python -X utf8 -I -B paper_updates/qa/0763/recheck.py
~~~

指向同系列第 757、758、761、762 篇的链接固定到上游同一提交的 PDF。若阅读器不能跳转到 PDF 具名目标，可按[落点表](../../qa/0763/links.json)中的英文页码定位。
