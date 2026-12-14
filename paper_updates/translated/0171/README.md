# 三线性 Hilbert 变换的 L³ 界

英文 93 页，中文 88 页。包含十节正文、两幅矢量图、一张参数表及 11 条双语文献。

在本目录下以 TeX Live 2026、Fandol 字体连续运行四次以下命令。

~~~sh
xelatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
~~~

返回仓库根目录，在新路径生成修补过 CMEX10 字符映射的 PDF，再执行中英文结构与引用核验。

~~~sh
python tools/cmex.py paper_updates/translated/0171/main.pdf paper_updates/runtime/171_zh.pdf
python tools/check.py
~~~

参见[校读与复核范围](../../qa/0171/notes.md)。
