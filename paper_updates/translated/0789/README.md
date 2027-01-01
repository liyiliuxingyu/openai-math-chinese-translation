# 阿贝尔簇的首项与算术体积

OpenAI，《算术张量曲线》系列 XV，2026 年 12 月 30 日。[中文 PDF](../../output/789_zh.pdf) · [原文](../../original/0789/paper.pdf) · [核验范围](../../qa/0789/notes.md)

可编辑入口为 `main.tex`。安装完整 TeX Live 后，在本目录的工作副本中运行四遍下列命令，使目录、书签与交叉引用稳定。

```sh
xelatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
```

译稿沿用 `ctexart` 默认的中文字体设置。随附 PDF 在 Windows 上用 XeLaTeX 编译，嵌入宋体（SimSun）、黑体（SimHei）和楷体（KaiTi）。在其他系统上，默认字体和分页可能不同。

发布时另用仓库的 `tools/cmex.py` 校正大号数学定界符的文字映射。原稿的三份文件见 [original/0789](../../original/0789/)，其中 `paper.tex` 可用 pdfLaTeX 编译。英中两份源码应在各自的工作副本中编译，避免辅助文件混用。

原文第 3–5 节比较两个算术体积与首项，第 6–10 节在整系数上追踪符号和格的指数，第 11–14 节处理相容基的存在性、唯一性及有限精度恢复。第 13 节特别区分通过有限精度检验的单位与精确解的剩余类。第 14 节给出恢复约化基所需的条件，未假定已知所有带符号的首项值。

原文用 WNCYR10 表示 Tate–Shafarevich 群的字母 Ш。源码在原字形旁标记复制或检索时应取的字符 U+0428。
