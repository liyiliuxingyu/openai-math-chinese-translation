# 平面多项式极限环的一致界（在译）

[英文原稿](../../original/0275/uniform-bounds-for-planar-polynomial-limit-cycles-September-24-2026.pdf)共 160 页。[入口](main.tex)已译题名和摘要，[文献](references.tex)完整保留 22 条原始著录并附中文题名。下表列出已译正文，行号取自英文源码。已译[证明路线](figures/proof-roadmap.tex)、[耦合带域](figures/coupled-bands.tex)、[保留的荷数](figures/retained-charges.tex)和[匹配自变量](figures/matching-arguments.tex)四幅图及图注，均为可编辑的 TikZ 源码。本文未计入全文篇数，也未收入合订本。

| 节 | 译文源码 | 英文行号 |
| --- | --- | --- |
| 1 | [sections/01-introduction.tex](sections/01-introduction.tex) | 1–284 |
| 2 | [sections/02-flags.tex](sections/02-flags.tex) | 1–917 |
| 3 | [sections/03-separation.tex](sections/03-separation.tex) | 1–1428 |
| 4 | [sections/04-calculus.tex](sections/04-calculus.tex) | 1–1144 |
| 5 | [sections/05-elimination.tex](sections/05-elimination.tex) | 1–1147 |
| 6 | [sections/06-additive.tex](sections/06-additive.tex) | 1–1748 |
| 7 | [sections/07-regular.tex](sections/07-regular.tex) | 1–679 |
| 8 | [sections/08-mixed.tex](sections/08-mixed.tex) | 1–1561 |
| 9 | [sections/09-subdivision.tex](sections/09-subdivision.tex) | 1–795 |
| 10 | [sections/10-terminal.tex](sections/10-terminal.tex) | 1–1201 |

从第 11 节[《投影、匹配与极限环计数》](../../original/0275/build/sections/11-counting.tex)第 1 行及首段续译。其余模块见 [progress.json](../../progress.json) 的 `draft.pending`。仅作临时试编时，在仓库根目录运行以下命令。脚本在临时目录中补入未译的英文模块，核对标签和文献编号后清理试样。此目录暂不提供独立编译的成品。

~~~sh
python -c "import sys,json;sys.path.insert(0,'tools');import check;check.check_draft(json.load(open('paper_updates/progress.json',encoding='utf-8')))"
~~~

参见[校读与复核范围](../../qa/0275/notes.md)。
