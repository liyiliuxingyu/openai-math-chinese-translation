# 超立方体拉姆齐数具有线性阶

英文 172 页，中文 146 页。包含十八节正文、附录 A、两幅 TikZ 图、两张表和 34 条文献题名。

在本目录下以 TeX Live 2026、Fandol 字体连续运行四次以下命令。

~~~sh
xelatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
~~~

返回仓库根目录，在新路径生成修补过 CMEX10 字符映射的 PDF，再执行中英文结构与引用核验。

~~~sh
python tools/cmex.py paper_updates/translated/0315/main.pdf paper_updates/runtime/315_zh.pdf
python tools/check.py
~~~

参见[校读与复核范围](../../qa/0315/notes.md)。
