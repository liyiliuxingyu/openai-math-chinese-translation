# 素数 2 处的 Fontaine–Mazur 模性

译自 OpenAI 于 2026 年 10 月 6 日发布的英文预印本。底本固定在 `openai/math@4eaee87548250b2682affda7d05d947c05554bae`，原文件位于工程的 `math_translation/original/0020`。各文件散列值见 `math_translation/qa/0020/original_file_hashes.json`。

## 已译范围与续译起点

`main.tex` 包含摘要，并依次载入 `sections/introduction.tex`、`sections/preliminaries.tex` 和 `sections/deformation.tex`。第 3 节的末尾为第 3.6 小节。本节选保留原文的定理、公式、图表与引文编号，图 1 的绘图代码可以编辑。下一处从原文 `build/sections/completed_forms.tex` 开头，即第 4 节 *Completed forms and their local parameters* 接续。第 4–8 节尚未翻译。

## 编译与引用

在本目录对 `main.tex` 连续运行三遍 XeLaTeX，使用工程提供的中文 TeX 资源或完整的 TeX Live 中文环境。节选所需书目已写入 `references_selected.tex`，编译本版本无须运行 BibTeX。

`source_refs.tex` 把尚未译到的交叉引用链接至锁定版本的英文 PDF，并记录其原编号和原 PDF 页码。后续增加章节时，若该标签已在中文版内定义，可将正文相应的 `\OriginalRef{键}` 改为 `\ref{键}`，并删除已经不用的外部映射。

`references.bib` 保存原稿全部 64 条书目的中英题名及原始书目信息。`references_selected.tex` 仅收录本节选引用的条目，方括号数字沿用英文全文的编号。后续续译增加引用时，应按英文全文编号补入。原稿和译文的授权见本目录 `LICENSE`。
