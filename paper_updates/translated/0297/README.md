# 科兰·德·韦尔迪埃染色猜想的一个反例

英文 131 页，中文 111 页。包含十六节正文、附录 A、B、3 幅 TikZ 图、2 张表及 27 条双语文献。

在本目录下以 TeX Live 2026、Fandol 字体连续运行四次以下命令。

~~~sh
xelatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
~~~

返回仓库根目录，在新路径生成修补过 CMEX10 字符映射的 PDF，再执行中英文结构与引用核验。

~~~sh
python tools/cmex.py paper_updates/translated/0297/main.pdf paper_updates/runtime/297_zh.pdf
python tools/check.py
~~~

参见[校读与复核范围](../../qa/0297/notes.md)。
