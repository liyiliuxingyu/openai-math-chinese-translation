# 有理数域上椭圆曲线的强 Birch–Swinnerton-Dyer 猜想

OpenAI，2026 年 12 月 25 日版。日期据[上游说明](../../original/0761/README.md)。题名页保留原文的空日期。英文 192 页，中文 177 页。

[中文 PDF](../../output/761_zh.pdf) · [中文 LaTeX 源码](main.tex) · [英文 PDF](../../original/0761/paper.pdf) · [英文 LaTeX 源码](../../original/0761/build/main.tex) · [校读记录](../../qa/0761/notes.md)

## 原稿说明中两段简介的中译

Birch–Swinnerton-Dyer 首项系数公式对 $\mathbb Q$ 上的每一条椭圆曲线都成立。例如，取导子为 389、秩为二的曲线 $E$，以及它分别由 $-2,-1$ 给出的扭曲 $F_0,F_1$，二者的秩分别为零和一。由[秩定理](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q-December-19-2026/paper.pdf)，在 $L(E,s)L(F_0,s)/L(F_1,s)^2$ 中，$1$ 处的零点相消。知道这个商的中心值和两个扭曲的首项系数，便可恢复 $L''(E,1)/2$。

本文根据较大整数处的精确样本确定这个商。在中心处，本文又将这个量算成 $E\times F_0$ 与 $F_1^2$ 的[算术体积](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-III-Periods-heights-and-regulators-December-25-2026/paper.pdf)之比。与具有复乘的曲线比较，就可得到例子中两个扭曲的首项系数。

以上为原作者的陈述。译库对本篇做了译文、结构、版面和有限算例核对，未独立验证一般数学结论。

## 编译与核对

中英文主文件各自含有参考文献和绘图源码。原稿使用 pdfLaTeX，依赖 TeX Live 的 pdfx 包中的 glyphtounicode-cmr.tex。原始构建和引用方法见[英文说明](../../original/0761/README.md#citation)。

在本目录用 TeX Live 2026 连续运行四次以下命令。中文按 ctexart 默认字体配置排版，其他平台采用的中文字体可能改变分页。仓库 PDF 在 Windows 上生成。

~~~sh
xelatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
~~~

在中文翻译仓库根目录运行以下命令。最后一条使用 Python 标准库，在单篇包的根目录也可将路径改为 qa/0761/recheck.py 运行。

~~~sh
python tools/structure.py paper_updates/original/0761/build paper_updates/translated/0761
python paper_updates/verify.py
python -X utf8 -I -B paper_updates/qa/0761/recheck.py
~~~

上述复算命令默认离线运行。在命令末尾加上 --database，还会下载固定版本的 Cremona 曲线表，核对 Git 对象编号、SHA-256 及所用的 20 条曲线记录。详见[复算输出](../../qa/0761/finite-checks.txt)。

指向同系列第 758、759、760 篇的链接固定到上游同一提交的 PDF。若阅读器不能跳转到 PDF 具名目标，可按[落点表](../../qa/0761/links.json)中的英文页码定位。
