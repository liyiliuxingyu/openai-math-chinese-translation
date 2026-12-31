# 综合算术上同调 III. 周期、高度与调节子

OpenAI，2026 年 12 月 25 日版。日期据[上游说明](../../original/0760/README.md)。题名页保留原文的空日期。英文 641 页，中文 566 页。

[中文 PDF](../../output/760_zh.pdf) · [中文 LaTeX 源码](main.tex) · [英文 PDF](../../original/0760/paper.pdf) · [英文 LaTeX 源码](../../original/0760/build/main.tex) · [校读记录](../../qa/0760/notes.md)

## 原稿说明中两段简介的中译

取导子为 389、秩为二的椭圆曲线 $E$，以及它由 $-2$ 给出的秩零扭曲 $E_0$ 和由 $-1$ 给出的秩一扭曲 $E_1$。曲面 $E\times E_0$ 和 $E_1^2$ 在几何上同构，而两者之间定义在 $\mathbb Q$ 上的同态全为零。本文比较这两个曲面的算术体积，即 Birch 和 Swinnerton-Dyer 猜想所预言的首项系数。

对于 $\mathbb Q$ 上几何同源且有理秩相同的任意两个阿贝尔簇，本文用行列式公式表示这两个体积的比。对每个簇，取它以分裂环面为核的一个扩张。在该扩张上沿闭路和通向有理点的路径积分，得到一个同时记录周期和高度的矩阵。同一批闭路和路径给出一组有理基，用来计算[整 Selmer 行列式](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-II-Comparison-to-Galois-cohomology-December-25-2026/paper.pdf)。[关于椭圆曲线的 BSD 论文](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-strong-Birch-and-Swinnerton-Dyer-conjecture-for-elliptic-curves-over-Q-December-25-2026/paper.pdf)证明，上述两个曲面的体积比等于两个 $L$ 函数之商的中心值。

以上为原作者的陈述。译库对本篇做了译文、结构、版面和有限算例核对，未独立验证一般数学结论。

## 编译与核对

中英文主文件各自含有参考文献和绘图源码。原稿使用 pdfLaTeX，依赖 TeX Live 的 pdfx 包中的 glyphtounicode-cmr.tex。原始构建和引用方法见[英文说明](../../original/0760/README.md#citation)。

在本目录用 TeX Live 2026 连续运行四次以下命令。中文按 ctexart 默认字体配置排版，其他平台采用的中文字体可能改变分页。仓库 PDF 在 Windows 上生成。

~~~sh
xelatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
~~~

在中文翻译仓库根目录运行以下命令。下载单篇包后，也可在解压目录将最后一条命令中的脚本路径改为 qa/0760/recheck.py 运行。

~~~sh
python tools/structure.py paper_updates/original/0760/build paper_updates/translated/0760
python paper_updates/verify.py
python -X utf8 -I -B paper_updates/qa/0760/recheck.py
~~~

[复算程序](../../qa/0760/recheck.py)只需 Python 标准库，离线检验有限算例。结果见[逐项输出](../../qa/0760/finite-checks.txt)。

第 757、758、759、761、762 篇的 27 处跨文引用固定到同一提交的英文 PDF。若阅读器未能跳至指定定理，可在[落点表](../../qa/0760/links.json)按篇号及目标查找页码。
