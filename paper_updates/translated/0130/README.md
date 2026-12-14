# 广义 Mukai 猜想

英文 19 页，中文 17 页。使用 TeX Live 2026 的 XeLaTeX 和 Fandol 字体，在本目录连续运行三轮。

~~~sh
xelatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
~~~

在仓库根目录运行 python tools/check.py，检查中英文结构、交叉引用和编译结果。详见[逐篇核对记录](../../qa/0130/notes.md)。
