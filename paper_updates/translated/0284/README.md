# 弱可逆质量作用系统的有界性与持久性

英文 16 页，中文 15 页。包含三节正文、1 幅 TikZ 图及 18 条双语文献。

在本目录下以 TeX Live 2026、Fandol 字体连续运行四次以下命令。

~~~sh
xelatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
~~~

返回仓库根目录，在新路径生成修补过 CMEX10 字符映射的 PDF，再执行中英文结构与引用核验。

~~~sh
python tools/cmex.py paper_updates/translated/0284/main.pdf paper_updates/runtime/284_zh.pdf
python tools/check.py
~~~

参见[校读与复核范围](../../qa/0284/notes.md)。
