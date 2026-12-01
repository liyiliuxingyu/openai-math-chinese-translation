# 素数 2 处的 Fontaine–Mazur 模性

译自 OpenAI 于 2026 年 10 月 6 日发布的英文预印本。底本固定在 `openai/math@4eaee87548250b2682affda7d05d947c05554bae`，原文件位于工程的 `math_translation/original/0020`。各文件散列值见 `math_translation/qa/0020/original_file_hashes.json`。

## 已译范围与续译起点

本节选包括摘要和第 1–4 节，保留原文的定理、公式、图表与引文编号。图 1 的绘图代码可编辑。第 4 节译至第 4.4 节“辅助级与可解基变换”末尾。第 5–8 节待译，下一处为第 5 节 *Propagation from a characteristic-two curve*（`build/sections/patching.tex`）。

## 编译与引用

在本目录对 `main.tex` 连续运行三遍 XeLaTeX，使用工程提供的中文 TeX 资源或完整的 TeX Live 中文环境。节选所需书目已写入 `references_selected.tex`，编译本版本无须运行 BibTeX。

`source_refs.tex` 把尚未译到的交叉引用链接至锁定版本的英文 PDF，并记录其原编号和原 PDF 页码。后续增加章节时，若该标签已在中文版内定义，可将正文相应的 `\OriginalRef{键}` 改为 `\ref{键}`，并删除已经不用的外部映射。

`references.bib` 保存原稿全部 64 条书目的中英题名及原始书目信息。`references_selected.tex` 仅收录本节选引用的条目，方括号数字沿用英文全文的编号。后续续译增加引用时，应按英文全文编号补入。原稿和译文的授权见本目录 `LICENSE`。
