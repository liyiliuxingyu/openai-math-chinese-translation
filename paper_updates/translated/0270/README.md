# 球面上的投影矩、球冠测度的正控制与 Riesz 估计

英文 29 页，中文 26 页。包含五节正文、一张无编号对照表及 15 条双语文献。

在本目录下以 TeX Live 2026、Fandol 字体连续运行四次以下命令。

~~~sh
xelatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
~~~

返回仓库根目录，在新路径生成修补过 CMEX10 字符映射的 PDF，再执行中英文结构与引用核验。

~~~sh
python tools/cmex.py paper_updates/translated/0270/main.pdf paper_updates/runtime/270_zh.pdf
python tools/check.py
~~~

参见[校读与复核范围](../../qa/0270/notes.md)。
