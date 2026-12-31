# 综合算术上同调 IV. 阿贝尔簇的 L 函数

OpenAI，2026 年 12 月 25 日版。日期据[上游说明](../../original/0762/README.md)。题名页保留原文的空日期。英文 315 页，中文 296 页。

[中文 PDF](../../output/762_zh.pdf) · [中文 LaTeX 源码](main.tex) · [英文 PDF](../../original/0762/paper.pdf) · [英文 LaTeX 源码](../../original/0762/build/main.tex) · [校读记录](../../qa/0762/notes.md)

## 原稿说明中两段简介的中译

对于数域上的每个阿贝尔簇，本文将 Euler 乘积延拓到中心点。在这里构造的每个分支上，函数在 $1$ 处的消失阶等于 Mordell–Weil 秩，首项系数的绝对值由 Birch 和 Swinnerton-Dyer 公式给出。

单凭[相对体积比较](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-III-Periods-heights-and-regulators-December-25-2026/paper.pdf)，对几何单同源类的每个 Galois 轨道都会留下一个常数。例如，即使已知所有椭圆曲线的首项系数，一个绝对单阿贝尔曲面所对应的常数仍无法确定。综合算术上同调中的一个同构同时实现所有素位处的 Lie 坐标。对它的行列式应用乘积公式，便可看出每个常数均为零。[一般情形的 BSD 论文](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/paper.pdf)从 $\Re s>1$ 出发构造了一个单值延拓，其首项系数为正。

以上为原作者的陈述。译库对本篇做了译文、结构、版面和有限算例核对，未独立验证一般数学结论。

## 编译与核对

中英文主文件各自含有参考文献和绘图源码。原稿使用 pdfLaTeX，依赖 TeX Live 的 pdfx 包中的 glyphtounicode-cmr.tex。原始构建和引用方法见[英文说明](../../original/0762/README.md#citation)。

在本目录用 TeX Live 2026 连续运行四次以下命令。中文按 ctexart 默认字体配置排版，其他平台采用的中文字体可能改变分页。仓库 PDF 在 Windows 上生成。

~~~sh
xelatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
~~~

在中文翻译仓库根目录运行以下命令。下载单篇包后，也可在解压目录将最后一条命令中的脚本路径改为 qa/0762/recheck.py 运行。

~~~sh
python tools/structure.py paper_updates/original/0762/build paper_updates/translated/0762
python paper_updates/verify.py
python -X utf8 -I -B paper_updates/qa/0762/recheck.py
~~~

[复算程序](../../qa/0762/recheck.py)只需 Python 标准库，离线检验有限算例。结果见[逐项输出](../../qa/0762/finite-checks.txt)。

第 758、759、760、761、763 篇的 51 处跨文引用固定到同一提交的英文 PDF。若阅读器未能跳至指定定理，可在[落点表](../../qa/0762/links.json)按篇号及目标查找页码。
