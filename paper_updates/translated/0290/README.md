# 混合变换的逐点多重遍历平均

英文 25 页，中文 22 页。包含六节正文、附录 A、1 幅矩阵矢量图及 18 条双语文献。

在本目录下以 TeX Live 2026、Fandol 字体连续运行四次以下命令。

~~~sh
xelatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
~~~

返回仓库根目录，在新路径生成修补过 CMEX10 字符映射的 PDF，再执行中英文结构与引用核验。

~~~sh
python tools/cmex.py paper_updates/translated/0290/main.pdf paper_updates/runtime/290_zh.pdf
python tools/check.py
~~~

参见[校读与复核范围](../../qa/0290/notes.md)。
