# 一般图与最大度至多为三的图上的变维 Weisfeiler–Leman 等价

英文 39 页，中文 34 页。包含八节正文、五幅图（六个 TikZ 绘图环境）、两张表及 12 条双语文献。

在本目录下以 TeX Live 2026、Fandol 字体连续运行四次以下命令。

~~~sh
xelatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
~~~

返回仓库根目录，在新路径生成修补过 CMEX10 字符映射的 PDF，再执行中英文结构与引用核验。

~~~sh
python tools/cmex.py paper_updates/translated/0257/main.pdf paper_updates/runtime/257_zh.pdf
python tools/check.py
~~~

参见[校读与复核范围](../../qa/0257/notes.md)。
