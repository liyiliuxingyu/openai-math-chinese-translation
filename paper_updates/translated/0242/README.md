# 三台机器上单位时间作业调度的多项式时间算法

英文 22 页，中文 20 页。包含十节正文、四幅矢量图、一张表及 13 条双语文献。

在本目录下以 TeX Live 2026、Fandol 字体连续运行四次以下命令。

~~~sh
xelatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
~~~

返回仓库根目录，在新路径生成修补过 CMEX10 字符映射的 PDF，再执行中英文结构与引用核验。

~~~sh
python tools/cmex.py paper_updates/translated/0242/main.pdf paper_updates/runtime/242_zh.pdf
python tools/check.py
~~~

参见[校读与复核范围](../../qa/0242/notes.md)。
