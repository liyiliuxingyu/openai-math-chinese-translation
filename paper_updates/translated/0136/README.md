# 六维情形的 Campana–Peternell 猜想

英文 27 页，中文 24 页。包含七节正文、两幅交换图、两表、附录程序与 30 条双语文献。附录从原稿目录读入程序，须保持本目录与 [英文原稿](../../original/0136/verification/verify.py) 的相对路径不变。

在本目录下以 TeX Live 2026、Fandol 字体连续运行四次以下命令。

~~~sh
xelatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
~~~

返回仓库根目录，在新路径生成修补过 CMEX10 字符映射的 PDF，再执行中英文结构与引用核验。

~~~sh
python tools/cmex.py paper_updates/translated/0136/main.pdf paper_updates/runtime/136_zh.pdf
python tools/check.py
~~~

参见[校读与复核范围](../../qa/0136/notes.md)。
