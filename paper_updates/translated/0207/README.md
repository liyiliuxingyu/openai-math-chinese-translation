# 对数空间的精确去随机化——L = RL = BPL

英文 108 页，中文 90 页。包含十三节正文、两幅矢量图、两表及 34 条双语文献。

在本目录下以 TeX Live 2026、Fandol 字体连续运行四次以下命令。

~~~sh
xelatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
~~~

返回仓库根目录，在新路径生成修补过 CMEX10 字符映射的 PDF，再执行中英文结构与引用核验。

~~~sh
python tools/cmex.py paper_updates/translated/0207/main.pdf paper_updates/runtime/207_zh.pdf
python tools/check.py
~~~

参见[校读与复核范围](../../qa/0207/notes.md)。
