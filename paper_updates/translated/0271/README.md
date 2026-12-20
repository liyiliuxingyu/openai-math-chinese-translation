# 存储量受限的推断中高斯观测的替代（在译）

[英文原稿](../../original/0271/paper.pdf)共 52 页。[入口](main.tex)已译题名和摘要，[文献](references.tex)完整保留 12 条原始著录并附中文题名。下表列出已译正文，行号取自英文源码。本文未计入全文篇数，也未收入合订本。

| 节 | 译文源码 | 英文行号 |
| --- | --- | --- |
| 1 | [sections/00-introduction.tex](sections/00-introduction.tex) | 1–267 |
| 2 | [sections/01-information-and-densities.tex](sections/01-information-and-densities.tex) | 1–367 |
| 3 | [sections/02-mixed-moments.tex](sections/02-mixed-moments.tex) | 1–322 |
| 4 | [sections/03-critical-radius.tex](sections/03-critical-radius.tex) | 1–236 |
| 5 | [sections/04-density-levels.tex](sections/04-density-levels.tex) | 1–690 |
| 6 | [sections/05-hybrids.tex](sections/05-hybrids.tex) | 1–756 |

从第 7 节[《有限高斯纤维测度下的比较》](../../original/0271/build/sections/06-fiber.tex)第 1 行及首段续译。其余模块见 [progress.json](../../progress.json) 的 `draft.pending`。仅作临时试编时，在仓库根目录运行以下命令。脚本在临时目录中补入未译的英文模块，核对标签和文献编号后清理试样。此目录暂不提供独立编译的成品。

~~~sh
python -c "import sys,json;sys.path.insert(0,'tools');import check;check.check_draft(json.load(open('paper_updates/progress.json',encoding='utf-8')))"
~~~

参见[校读与复核范围](../../qa/0271/notes.md)。
