# 连续相空间叶状结构产生解析焦散线领形邻域（在译）

[英文原稿](../../original/0280/paper.pdf)共 27 页。[入口](main.tex)已译题名和摘要，[图 1](figures/phase-to-caustic.tex)保留可编辑的 TikZ 源码，已译图内文字与图注。[文献](references.tex)完整保留 16 条原始著录并附中文题名。下表列出已译正文，行号取自英文源码。本文未计入全文篇数，也未收入合订本。

| 节 | 译文源码 | 英文行号 |
| --- | --- | --- |
| 1 | [sections/introduction.tex](sections/introduction.tex) | 1–205 |
| 2 | [sections/geometry.tex](sections/geometry.tex) | 1–429 |
| 3 | [sections/analytic.tex](sections/analytic.tex) | 1–395 |

从第 4 节[《掠射边界处的联合解析性》](../../original/0280/build/sections/joint.tex)第 1 行及首段续译。其余模块见 [progress.json](../../progress.json) 的 `draft.pending`。仅作临时试编时，在仓库根目录运行以下命令。脚本在临时目录中补入未译的英文模块，核对标签和文献编号后清理试样。此目录暂不提供独立编译的成品。

~~~sh
python -c "import sys,json;sys.path.insert(0,'tools');import check;check.check_draft(json.load(open('paper_updates/progress.json',encoding='utf-8')))"
~~~

参见[校读与复核范围](../../qa/0280/notes.md)。
