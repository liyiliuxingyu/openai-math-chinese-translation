# 强细树的多项式时间构造

英文 38 页，中文 35 页。包含七节正文、附录 A、一幅 TikZ 图和 26 条文献题名。

在本目录下以 TeX Live 2026、Fandol 字体连续运行四次以下命令。

~~~sh
xelatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
~~~

返回仓库根目录，在新路径生成修补过 CMEX10 字符映射的 PDF，再执行中英文结构与引用核验。

~~~sh
python tools/cmex.py paper_updates/translated/0319/main.pdf paper_updates/runtime/319_zh.pdf
python tools/check.py
~~~

参见[校读与复核范围](../../qa/0319/notes.md)。
