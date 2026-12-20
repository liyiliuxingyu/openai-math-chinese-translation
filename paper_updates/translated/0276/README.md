# 五次 Liénard 系统的两个极限环（在译）

[英文原稿](../../original/0276/two-limit-cycles-for-quintic-lienard-systems-September-24-2026.pdf)共 40 页。[入口](main.tex)已译题名和摘要，[文献](sections/references.tex)完整保留 15 条原始著录并附中文题名。下表列出已译正文，行号取自英文源码。已译[弧坐标图](figures/half-arcs.tex)的图注并保留可编辑的 TikZ 源码。本文未计入全文篇数，也未收入合订本。

| 节 | 译文源码 | 英文行号 |
| --- | --- | --- |
| 1 | [sections/introduction.tex](sections/introduction.tex) | 1–133 |
| 2 | [sections/arcs.tex](sections/arcs.tex) | 1–629 |
| 3 | [sections/fitting.tex](sections/fitting.tex) | 1–653 |

从第 4 节[《二次模型的一个微分不等式》](../../original/0276/build/sections/model.tex)第 1 行及首段续译。其余模块见 [progress.json](../../progress.json) 的 `draft.pending`。仅作临时试编时，在仓库根目录运行以下命令。脚本在临时目录中补入未译的英文模块，核对标签和文献编号后清理试样。此目录暂不提供独立编译的成品。

~~~sh
python -c "import sys,json;sys.path.insert(0,'tools');import check;check.check_draft(json.load(open('paper_updates/progress.json',encoding='utf-8')))"
~~~

参见[校读与复核范围](../../qa/0276/notes.md)。
