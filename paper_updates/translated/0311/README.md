# Kazhdan–Lusztig 多项式的组合不变性

英文 31 页，中文 27 页。包含六节正文、一张表、两幅 TikZ 图和 31 条文献题名。

在本目录下以 TeX Live 2026、Fandol 字体连续运行四次以下命令。

~~~sh
xelatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
~~~

返回仓库根目录，在新路径生成修补过 CMEX10 字符映射的 PDF，再执行中英文结构与引用核验。

~~~sh
python tools/cmex.py paper_updates/translated/0311/main.pdf paper_updates/runtime/311_zh.pdf
python tools/check.py
~~~

参见[校读与复核范围](../../qa/0311/notes.md)。
