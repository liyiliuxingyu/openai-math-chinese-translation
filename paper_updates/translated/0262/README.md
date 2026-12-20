# PCP-for-PPAD 猜想的拟线性约化（在译）

[英文原稿](../../original/0262/paper.pdf)共 147 页。[入口](main.tex)已译题名和摘要，[文献](references.tex)完整保留 34 条原始著录并附中文题名。下表列出已译正文，行号取自英文源码。本文未计入全文篇数，也未收入合订本。

| 节 | 译文源码 | 英文行号 |
| --- | --- | --- |
| 1 | [sections/01-introduction.tex](sections/01-introduction.tex) | 1–393 |
| 2 | [sections/02-macrograph.tex](sections/02-macrograph.tex) | 1–436 |
| 3 | [sections/03-outer-codes.tex](sections/03-outer-codes.tex) | 1–1006 |
| 4 | [sections/04-outer-programs.tex](sections/04-outer-programs.tex) | 1–864 |
| 5 | [sections/05-outer-representation.tex](sections/05-outer-representation.tex) | 1–696 |
| 6 | [sections/06-outer-composition.tex](sections/06-outer-composition.tex) | 1–1183 |
| 7 | [sections/07-inner-algebra.tex](sections/07-inner-algebra.tex) | 1–1552 |
| 8 | [sections/08-inner-binary.tex](sections/08-inner-binary.tex) | 1–1379 |
| 9 | [sections/09-inner-gadget.tex](sections/09-inner-gadget.tex) | 1–817 |
| 10 | [sections/10-geometry.tex](sections/10-geometry.tex) | 1–1167 |

从第 11 节[《对博弈和市场的推论》](../../original/0262/build/sections/11-weak-nash.tex)第 1 行及首段续译。其余模块见 [progress.json](../../progress.json) 的 `draft.pending`。仅作临时试编时，在仓库根目录运行以下命令。脚本在临时目录中补入未译的英文模块，核对标签和文献编号后清理试样。此目录暂不提供独立编译的成品。

~~~sh
python -c "import sys,json;sys.path.insert(0,'tools');import check;check.check_draft(json.load(open('paper_updates/progress.json',encoding='utf-8')))"
~~~

参见[校读与复核范围](../../qa/0262/notes.md)。
