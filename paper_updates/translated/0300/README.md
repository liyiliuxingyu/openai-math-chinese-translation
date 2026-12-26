# 等差数列的拟多项式界

英文 198 页，中文 166 页。包含十一节正文、附录 A–I、三幅 TikZ 图、两张表以及 48 条参考文献及其中文题名。

在本目录下以 TeX Live 2026、Fandol 字体连续运行四次以下命令。

~~~sh
xelatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
~~~

返回仓库根目录，在新路径生成修补过 CMEX10 字符映射的 PDF，再执行中英文结构与引用核验。

~~~sh
python tools/cmex.py paper_updates/translated/0300/main.pdf paper_updates/runtime/300_zh.pdf
python tools/check.py
~~~

参见[校读与复核范围](../../qa/0300/notes.md)。
