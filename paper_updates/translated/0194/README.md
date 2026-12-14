# ℓ₁ 中的编辑距离——指数中相差常数因子的匹配上下界

英文 15 页，中文 13 页。包含五节正文、一幅矢量图及 10 条双语文献。

在本目录下以 TeX Live 2026、Fandol 字体连续运行四次以下命令。

~~~sh
xelatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
~~~

返回仓库根目录，在新路径生成修补过 CMEX10 字符映射的 PDF，再执行中英文结构与引用核验。

~~~sh
python tools/cmex.py paper_updates/translated/0194/main.pdf paper_updates/runtime/194_zh.pdf
python tools/check.py
~~~

参见[校读与复核范围](../../qa/0194/notes.md)。
