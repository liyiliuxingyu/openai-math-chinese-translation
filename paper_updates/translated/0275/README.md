# 平面多项式极限环的一致界

英文 160 页，中文 133 页。包含十一节正文、记号表、锚点与变量对照表、比值表、两张时钟分类表、四幅 TikZ 图及 22 条双语文献。

在本目录下以 TeX Live 2026、Fandol 字体连续运行四次以下命令。

~~~sh
xelatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
~~~

返回仓库根目录，在新路径生成修补过 CMEX10 字符映射的 PDF，再执行中英文结构与引用核验。

~~~sh
python tools/cmex.py paper_updates/translated/0275/main.pdf paper_updates/runtime/275_zh.pdf
python tools/check.py
~~~

参见[校读与复核范围](../../qa/0275/notes.md)。
