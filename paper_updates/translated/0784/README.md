# 典范 Langlands 群及其局部映射

OpenAI，《算术张量曲线》系列 X，2026 年 12 月 30 日。[中文 PDF](../../output/784_zh.pdf) · [原文](../../original/0784/paper.pdf) · [核验范围](../../qa/0784/notes.md)

可编辑入口为 `main.tex`。安装完整 TeX Live 后，在本目录的工作副本中运行四遍下列命令，使目录、书签与交叉引用稳定。

```sh
xelatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
```

译稿沿用 `ctexart` 默认的中文字体设置。随附 PDF 在 Windows 上用 XeLaTeX 编译，嵌入宋体（SimSun）、黑体（SimHei）和楷体（KaiTi）。在其他系统上，默认字体和分页可能不同。

发布时另用仓库的 `tools/cmex.py` 校正大号数学定界符的文字映射。原稿的三份文件见 [original/0784](../../original/0784/)，其中 `paper.tex` 可用 pdfLaTeX 编译。英中两份源码应在各自的工作副本中编译，避免辅助文件混用。

第 9 节把谱迹条件列为假设。第 10 节给出两种等价，并在例 10.5 中说明特定选取下两种等价给出的单值算子秩可以不同。
