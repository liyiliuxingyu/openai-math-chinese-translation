# 单个变换的 Rokhlin 多重混合问题（在译）

[英文原稿](../../original/0278/paper.pdf)共 40 页。[入口](main.tex)已译题名和摘要，[图 1](figures/operator-square.tex)保留 TikZ 矢量图并译出图注。[文献](references.tex)完整保留 21 条原始著录并附中文题名。下表列出已译正文，行号取自英文源码。英文的 main.bbl 来自 BibTeX 复编，另存以核对文献。本文未计入全文篇数，也未收入合订本。

| 节 | 译文源码 | 英文行号 |
| --- | --- | --- |
| 1 | [sections/01-introduction.tex](sections/01-introduction.tex) | 1–194 |
| 2 | [sections/02-reduction.tex](sections/02-reduction.tex) | 1–145 |
| 3 | [sections/03-arrays.tex](sections/03-arrays.tex) | 1–590 |
| 4 | [sections/04-operators.tex](sections/04-operators.tex) | 1–657 |

从第 5 节[《可测标号与有限块》](../../original/0278/build/sections/05-labels-blocks.tex)第 1 行及首段续译。其余模块见 [progress.json](../../progress.json) 的 `draft.pending`。仅作临时试编时，在仓库根目录运行以下命令。脚本在临时目录中补入未译的英文模块，核对标签和文献编号后清理试样。此目录暂不提供独立编译的成品。

~~~sh
python -c "import sys,json;sys.path.insert(0,'tools');import check;check.check_draft(json.load(open('paper_updates/progress.json',encoding='utf-8')))"
~~~

参见[校读与复核范围](../../qa/0278/notes.md)。
