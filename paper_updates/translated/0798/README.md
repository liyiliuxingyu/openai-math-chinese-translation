# 算术谱流与有理点的高度

OpenAI，《算术张量曲线》系列 XVIII，2026 年 12 月 30 日。[中文 PDF](../../output/798_zh.pdf) · [原文](../../original/0798/paper.pdf) · [核验范围](../../qa/0798/notes.md)

可编辑入口为 `main.tex`。安装完整 TeX Live 后，在本目录的工作副本中运行四遍下列命令，使目录、书签与交叉引用稳定。

```sh
xelatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
```

译稿沿用 `ctexart` 默认的中文字体设置。随附 PDF 在 Windows 上用 XeLaTeX 编译，嵌入宋体（SimSun）、黑体（SimHei）和楷体（KaiTi）。在其他系统上，默认字体和分页可能不同。

发布时另用仓库的 `tools/cmex.py` 校正大号数学定界符的文字映射。原稿的三份文件见 [original/0798](../../original/0798/)，其中 `paper.tex` 可用 pdfLaTeX 编译。英中两份源码应在各自的工作副本中编译，避免辅助文件混用。

文中考察定义在有理数域上的无复乘椭圆曲线。改变好素数处的 Euler 因子后，中心零点分裂为若干分支。图 1 画的是三重零点的分裂。零点的轨迹给出速度，分支上的高度份额还取决于点的 Kummer 类。第 12 节的归一化使各分量的范数平方之和等于典范高度的两倍。

图 1 沿用原稿的 TikZ 绘图命令，翻译图中文字。字母 Ш 保留原稿的 WNCYR10 字形，同时在 PDF 中标记 U+0428，便于复制和检索。
