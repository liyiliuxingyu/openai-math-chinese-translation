# 射影化下的 Virasoro 约束

英文 41 页，中文 42 页。按照英文入口文件顺序编排题名、作者、日期、摘要、8 节正文、TikZ 图和 21 条双语参考文献。

译稿沿用 `ctexart` 默认的中文字体设置。随附 PDF 在 Windows 上用 XeLaTeX 编译，嵌入宋体（SimSun）、黑体（SimHei）和楷体（KaiTi）。在其他系统上，默认字体和分页可能不同。

在本目录的工作副本中用 TeX Live 2026 连续运行三次以下命令。

~~~sh
xelatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
~~~

在仓库根目录执行 python tools/check.py 进行中英对照编译和结构检查。见[校读范围和待核实事项](../../qa/0132/notes.md)。
