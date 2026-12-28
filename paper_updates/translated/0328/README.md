# 将任意图分解为线性数量的圈与单边

英文 32 页，中文 28 页。包含七节正文、图 1 的提升示意图、式 (2.1) 至 (7.21)、全部证明和 11 条参考文献。

在本目录下以 TeX Live 2026、Fandol 字体连续运行四次以下命令。

~~~sh
xelatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
~~~

返回仓库根目录，在新路径生成修补过 CMEX10 字符映射的 PDF，再执行中英文结构与引用核验。

~~~sh
python tools/cmex.py paper_updates/translated/0328/main.pdf paper_updates/runtime/328_zh.pdf
python tools/check.py
~~~

参见[校读与复核范围](../../qa/0328/notes.md)。
