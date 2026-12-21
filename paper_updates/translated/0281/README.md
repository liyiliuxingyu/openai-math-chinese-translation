# 具有连续焦散线领形邻域的光滑台球的刚性

英文 146 页，中文 126 页。包含十一节正文、1 张表、5 幅图（6 个 TikZ 绘图环境）及 24 条双语文献。

在本目录下以 TeX Live 2026、Fandol 字体连续运行四次以下命令。

~~~sh
xelatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
~~~

返回仓库根目录，在新路径生成修补过 CMEX10 字符映射的 PDF，再执行中英文结构与引用核验。

~~~sh
python tools/cmex.py paper_updates/translated/0281/main.pdf paper_updates/runtime/281_zh.pdf
python tools/check.py
~~~

参见[校读与复核范围](../../qa/0281/notes.md)。
