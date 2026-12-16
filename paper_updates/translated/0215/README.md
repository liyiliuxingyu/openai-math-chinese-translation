# 低于 2.258 的复矩阵乘法指数与矩形情形的界

英文 83 页，中文 73 页。包含十四节正文、两篇附录、一幅矢量图、七张表及 33 条双语文献。

在本目录下以 TeX Live 2026、Fandol 字体连续运行四次以下命令。

~~~sh
xelatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
~~~

返回仓库根目录，在新路径生成修补过 CMEX10 字符映射的 PDF，再执行中英文结构与引用核验。

~~~sh
python tools/cmex.py paper_updates/translated/0215/main.pdf paper_updates/runtime/215_zh.pdf
python tools/check.py
~~~

参见[校读与复核范围](../../qa/0215/notes.md)。
