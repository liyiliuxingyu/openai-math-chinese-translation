# 综合算术上同调 II. 与 Galois 上同调的比较

OpenAI，2026 年 12 月 25 日版。日期据[上游说明](../../original/0759/README.md)。题名页保留原文的空日期。英文 546 页，中文 490 页。

[中文 PDF](../../output/759_zh.pdf) · [中文 LaTeX 源码](main.tex) · [英文 PDF](../../original/0759/paper.pdf) · [英文 LaTeX 源码](../../original/0759/build/main.tex) · [校读记录](../../qa/0759/notes.md)

## 原稿说明中两段简介的中译

通过有限检验，可以确认数域 $k$ 上的阿贝尔簇 $A$ 的指定点张成 $A(k)\otimes_{\mathbb Z}\mathbb Q$。在每一级 $p^m$，将 Selmer 群对这些点的 Kummer 类所生成的子群取商。若相邻两级的商群的阶相等，即可确认张成性。[Tate–Shafarevich 群的有限性](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026/paper.pdf)保证，能张成的一列点最终会通过检验。

本文通过对[算术截面](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/paper.pdf)作 Laurent 展开，恢复 Galois 局部化图表，精确到导出同构。比较时使用辅助有限系数，并对每个系数素数使用一个分圆层。Selmer 比较确定每个点所对应的类的像。[论周期与高度的论文](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-III-Periods-heights-and-regulators-December-25-2026/paper.pdf)用整系数比较来计算调节子。

以上为原作者的陈述。译库对本篇做了译文、结构、版面和有限算例核对，未独立验证一般数学结论。

## 编译与核对

中英文主文件各自含有参考文献和绘图源码。原稿使用 pdfLaTeX，依赖 TeX Live 的 pdfx 包中的 glyphtounicode-cmr.tex。原始构建和引用方法见[英文说明](../../original/0759/README.md#citation)。

在本目录用 TeX Live 2026 连续运行四次以下命令。中文按 ctexart 默认字体配置排版，其他平台采用的中文字体可能改变分页。仓库 PDF 在 Windows 上生成。

~~~sh
xelatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
~~~

在中文翻译仓库根目录运行以下命令。下载单篇包后，也可在解压目录将最后一条命令中的脚本路径改为 qa/0759/recheck.py 运行。

~~~sh
python tools/structure.py paper_updates/original/0759/build paper_updates/translated/0759
python paper_updates/verify.py
python -X utf8 -I -B paper_updates/qa/0759/recheck.py
~~~

[复算程序](../../qa/0759/recheck.py)只需 Python 标准库，离线检验有限算例。结果见[逐项输出](../../qa/0759/finite-checks.txt)。

第 758、760、762 篇的 15 处跨文引用固定到同一提交的英文 PDF。若阅读器未能跳至指定定理，可在[落点表](../../qa/0759/links.json)按篇号及目标查找页码。
