# 无平方差集的幂次改进

英文 48 页，中文 42 页。包含九节正文、两幅图、参数表、16 条参考文献及完整的幂次改进归纳论证。

在本目录下以 TeX Live 2026、Fandol 字体连续运行四次以下命令。

~~~sh
xelatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
~~~

返回仓库根目录，在新路径生成修补过 CMEX10 字符映射的 PDF，再执行中英文结构与引用核验。

~~~sh
python tools/cmex.py paper_updates/translated/0331/main.pdf paper_updates/runtime/331_zh.pdf
python tools/check.py
~~~

参见[校读与复核范围](../../qa/0331/notes.md)。
