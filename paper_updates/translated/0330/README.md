# 素数自变量处多项式差问题的幂次改进

英文 42 页，中文 37 页。包含七节正文、一幅 TikZ 图与 27 条文献，素数自变量、反射正分布、Fourier 提升、Vaughan 恒等式与递降归纳。

在本目录下以 TeX Live 2026、Fandol 字体连续运行四次以下命令。

~~~sh
xelatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
~~~

返回仓库根目录，在新路径生成修补过 CMEX10 字符映射的 PDF，再执行中英文结构与引用核验。

~~~sh
python tools/cmex.py paper_updates/translated/0330/main.pdf paper_updates/runtime/330_zh.pdf
python tools/check.py
~~~

参见[校读与复核范围](../../qa/0330/notes.md)。
