# 半对数典范对数 Calabi–Yau 对的一致指数

OpenAI 著，原文日期为 2026 年 10 月 5 日。中文版包括摘要、七节正文、引言所附研究史、导子回路图与参考文献。书目保留原文著录并附中文译题。第 5 节的两段子文件与研究史均由主文件递归载入。

## 编译中文版

在包含本文件的目录中运行以下命令。使用包含 ctex、Fandol 中文字体、XeLaTeX、TikZ、natbib 与 xurl 的 TeX Live 环境。三遍编译依次写出标签与书目数据、更新引用与目录、稳定分页。

```sh
export SOURCE_DATE_EPOCH=1790380800 FORCE_SOURCE_DATE=1
xelatex -no-pdf -no-shell-escape -halt-on-error -interaction=nonstopmode main.tex
xelatex -no-pdf -no-shell-escape -halt-on-error -interaction=nonstopmode main.tex
xelatex -no-shell-escape -halt-on-error -interaction=nonstopmode main.tex
```

入口为 `main.tex`，输出为 `main.pdf`。可直接编辑 `sections/`、`research/history.tex` 和 `abstract.tex`。正文编译使用随附的双语排版书目 `references.tex`；结构化书目在 `references.bib` 中。若修改条目，应同时更新两份书目。

固定上游版本为 `openai/math@4eaee87548250b2682affda7d05d947c05554bae`，目录为 `preprints/Uniform-indices-for-semi-log-canonical-log-Calabi-Yau-pairs-October-5-2026`。
