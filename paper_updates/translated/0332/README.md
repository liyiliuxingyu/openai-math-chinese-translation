# 平面点集平分直线数的幂次改进

英文 31 页，中文 26 页。包含八节、两幅 TikZ 图、一张测度表及 21 条参考文献。

在本目录下以 TeX Live 2026、Fandol 字体连续运行四次以下命令。

~~~sh
xelatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
~~~

返回仓库根目录，在新路径生成修补过 CMEX10 字符映射的 PDF，再执行中英文结构与引用核验。

~~~sh
python tools/cmex.py paper_updates/translated/0332/main.pdf paper_updates/runtime/332_zh.pdf
python tools/check.py
~~~

参见[校读与复核范围](../../qa/0332/notes.md)。
