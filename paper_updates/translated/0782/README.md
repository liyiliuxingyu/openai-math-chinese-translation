# Higgs 丛、对数联络与消失阶

OpenAI，《算术张量曲线》系列 IX，2026 年 12 月 30 日。[中文 PDF](../../output/782_zh.pdf) · [原文](../../original/0782/paper.pdf) · [核验范围](../../qa/0782/notes.md)

可编辑入口为 `main.tex`。安装完整 TeX Live 后，在本目录的工作副本中运行四遍下列命令，使目录、书签与交叉引用稳定。

```sh
xelatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
```

译稿沿用 `ctexart` 默认的中文字体设置。随附 PDF 在 Windows 上用 XeLaTeX 编译，嵌入宋体（SimSun）、黑体（SimHei）和楷体（KaiTi）。在其他系统上，默认字体和分页可能不同。

发布时另用仓库的 `tools/cmex.py` 校正大号数学定界符的文字映射。原稿的三份文件见 [original/0782](../../original/0782/)，其中 `paper.tex` 可用 pdfLaTeX 编译。英中两份源码应在各自的工作副本中编译，避免辅助文件混用。

第 7 节给出以相对类为第一变元的杯积。第 11 节的平坦提升在无穷处加入二次修正，保留全部有限地方的留数。第 14 节在标记集以外的有限地方要求扩张在忘掉滤过后分裂。原文并未要求标记集包含所有附加单值作用的支集。
