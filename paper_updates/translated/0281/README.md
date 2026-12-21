# 具有连续焦散线领形邻域的光滑台球的刚性（在译）

[英文原稿](../../original/0281/paper.pdf)共 146 页。[入口](main.tex)已译题名和摘要，[图 1–5](figures/)保留可编辑的 TikZ 源码，已译图内文字与图注。[文献](references.tex)完整保留 24 条原始著录并附中文题名。下表列出已译正文，行号取自英文源码。本文未计入全文篇数，也未收入合订本。

| 节 | 译文源码 | 英文行号 |
| --- | --- | --- |
| 1 | [sections/01-introduction.tex](sections/01-introduction.tex) | 1–193 |
| 2 | [sections/02-analytic.tex](sections/02-analytic.tex) | 1–956 |
| 3 | [sections/03-joint.tex](sections/03-joint.tex) | 1–815 |
| 4 | [sections/04-continuation.tex](sections/04-continuation.tex) | 1–1523 |
| 5 | [sections/05-shapes.tex](sections/05-shapes.tex) | 1–765 |
| 6 | [sections/06-cones.tex](sections/06-cones.tex) | 1–987 |
| 7 | [sections/07-profiles.tex](sections/07-profiles.tex) | 1–1093 |
| 8 | [sections/08-critical.tex](sections/08-critical.tex) | 1–1161 |
| 9 | [sections/09-model.tex](sections/09-model.tex) | 1–1884 |

从第 10 节[《奇周期切片及其停止几何》](../../original/0281/build/sections/10-odd-slice.tex)第 1 行及首段续译。其余模块见 [progress.json](../../progress.json) 的 `draft.pending`。仅作临时试编时，在仓库根目录运行以下命令。脚本在临时目录中补入未译的英文模块，核对标签和文献编号后清理试样。此目录暂不提供独立编译的成品。

~~~sh
python -c "import sys,json;sys.path.insert(0,'tools');import check;check.check_draft(json.load(open('paper_updates/progress.json',encoding='utf-8')))"
~~~

参见[校读与复核范围](../../qa/0281/notes.md)。
