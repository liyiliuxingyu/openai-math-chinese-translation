# Artin 扭曲与等变 Birch–Swinnerton-Dyer 猜想

OpenAI，2026 年 12 月 25 日版。日期据[上游说明](../../original/0764/README.md)。题名页保留原文的空日期。英文 210 页，中文 205 页。

[中文 PDF](../../output/764_zh.pdf) · [中文 LaTeX 源码](main.tex) · [英文 PDF](../../original/0764/paper.pdf) · [英文 LaTeX 源码](../../original/0764/build/main.tex) · [校读记录](../../qa/0764/notes.md)

## 原稿说明中三段简介的中译

给定数域上的一个阿贝尔簇和一个有限 Galois 扩张，每个不可约 Artin 扭曲在 $1$ 处的阶都等于相应表示在该扩张上的 Mordell–Weil 群的复化中的重数。本文算出首项系数的模。对于取有理值的特征标，[中间域上的 BSD 公式](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/paper.pdf)给出该系数本身。相位的一般算术公式和整系数等变 Tamagawa 数猜想仍是未解决的问题。

五次扩张的例子再次用到[秩为一的扭曲 $F_1$](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-strong-Birch-and-Swinnerton-Dyer-conjecture-for-elliptic-curves-over-Q-December-25-2026/paper.pdf)。对扩张 $\mathbb Q(\zeta_{11})^+/\mathbb Q$，在 $F_1$ 上以 $(13,33)$ 为目标点的迹方程处处局部有解。它的类在迹核的 Tate–Shafarevich 群中的阶为五，故该方程没有有理解。对于该扩张的四个非平凡特征标，高度配对和 Gauss 和确定导数的相位。

第 17 节把[较大整数处的值](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-strong-Birch-and-Swinnerton-Dyer-conjecture-for-elliptic-curves-over-Q-December-25-2026/paper.pdf)与高度分歧特征标所对应的首项系数结合起来，证明 $\mathbb Q$ 上椭圆曲线的 Kato 分圆主猜想在不含二的高度一素理想处成立。

以上为原作者的陈述。译库对本篇做了译文、结构、版面和有限算例核对，未独立验证一般数学结论。

## 编译与核对

中英文主文件各自含有参考文献和绘图源码。原稿使用 pdfLaTeX，依赖 TeX Live 的 pdfx 包中的 glyphtounicode-cmr.tex。原始构建和引用方法见[英文说明](../../original/0764/README.md#citation)。

在本目录用 TeX Live 2026 连续运行四次以下命令。中文按 ctexart 默认字体配置排版，其他平台采用的中文字体可能改变分页。仓库 PDF 在 Windows 上生成。

~~~sh
xelatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
~~~

在中文翻译仓库根目录运行以下命令。最后一条使用 Python 标准库，在单篇包的根目录也可将路径改为 qa/0764/recheck.py 运行。

~~~sh
python tools/structure.py paper_updates/original/0764/build paper_updates/translated/0764
python paper_updates/verify.py
python -X utf8 -I -B paper_updates/qa/0764/recheck.py
~~~

上述复算命令默认离线运行。在命令末尾加上 --database，还会下载并核对两份固定版本的公开数据文件，复查第 28 节的数据库记录及 24 组 Euler 因子数据。下载的加载脚本只作字节校验，不执行。详见[复算输出](../../qa/0764/finite-checks.txt)。

指向同系列第 757、760、761、763 篇的链接固定到上游同一提交的 PDF。若阅读器不能跳转到 PDF 具名目标，可按[落点表](../../qa/0764/links.json)中的英文页码定位。
