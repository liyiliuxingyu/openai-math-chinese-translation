# 具有单重 Lebesgue 谱的三维环面光滑微分同胚（在译）

[英文原稿](../../original/0277/paper.pdf)共 30 页。[入口](main.tex)已译题名和摘要，[文献](references.tex)完整保留 15 条原始著录并附中文题名。下表列出已译正文，行号取自英文源码。英文的 main.bbl 来自 BibTeX 复编，另存以核对文献。本文未计入全文篇数，也未收入合订本。

| 节 | 译文源码 | 英文行号 |
| --- | --- | --- |
| 1 | [sections/01-introduction.tex](sections/01-introduction.tex) | 1–144 |
| 2 | [sections/02-passages.tex](sections/02-passages.tex) | 1–505 |
| 3 | [sections/03-signals.tex](sections/03-signals.tex) | 1–459 |

从第 4 节[《有限块与预测》](../../original/0277/build/sections/04-blocks.tex)第 1 行及首段续译。其余模块见 [progress.json](../../progress.json) 的 `draft.pending`。仅作临时试编时，在仓库根目录运行以下命令。脚本在临时目录中补入未译的英文模块，核对标签和文献编号后清理试样。此目录暂不提供独立编译的成品。

~~~sh
python -c "import sys,json;sys.path.insert(0,'tools');import check;check.check_draft(json.load(open('paper_updates/progress.json',encoding='utf-8')))"
~~~

参见[校读与复核范围](../../qa/0277/notes.md)。
