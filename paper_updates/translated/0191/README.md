# 任意维数下的高斯螺旋桨界

英文 26 页，中文 24 页。包含六节正文、数值证书附录、两幅矢量图、五表及 10 条双语文献。

在本目录下以 TeX Live 2026、Fandol 字体连续运行四次以下命令。

~~~sh
xelatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
~~~

返回仓库根目录，在新路径生成修补过 CMEX10 字符映射的 PDF，再执行中英文结构与引用核验。

~~~sh
python tools/cmex.py paper_updates/translated/0191/main.pdf paper_updates/runtime/191_zh.pdf
python tools/check.py
~~~

参见[校读与复核范围](../../qa/0191/notes.md)。
