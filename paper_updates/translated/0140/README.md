# 上同调传递与等变反典范截面

英文 43 页，中文 40 页。包含十四节正文、比较表、交换图及 31 条双语文献。

在本目录下以 TeX Live 2026、Fandol 字体连续运行四次以下命令。

~~~sh
xelatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
~~~

返回仓库根目录，在新路径生成修补过 CMEX10 字符映射的 PDF，再执行中英文结构与引用核验。

~~~sh
python tools/cmex.py paper_updates/translated/0140/main.pdf paper_updates/runtime/140_zh.pdf
python tools/check.py
~~~

参见[校读与复核范围](../../qa/0140/notes.md)。
