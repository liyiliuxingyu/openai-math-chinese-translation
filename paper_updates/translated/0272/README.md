# 无噪声高斯回归中存储量与样本量下界的子球面方法（在译）

[英文原稿](../../original/0272/paper.pdf)共 25 页。[入口](main.tex)已译题名和摘要，[文献](references.tex)完整保留 8 条原始著录并附中文题名。下表列出已译正文，行号取自英文源码。第 2 节所用的[图 1](figures/residual-sphere.tex)保留为可编辑的 TikZ 源码。第 5 节采用主文件中指定的输入次序，并非按文件名排序。本文未计入全文篇数，也未收入合订本。

| 节 | 译文源码 | 英文行号 |
| --- | --- | --- |
| 1 | [sections/00-introduction.tex](sections/00-introduction.tex) | 1–255 |
| 2 | [sections/01-residual-spheres.tex](sections/01-residual-spheres.tex) | 1–304 |
| 3 | [sections/02-subspace-moments.tex](sections/02-subspace-moments.tex) | 1–121 |
| 4 | [sections/03-stopping.tex](sections/03-stopping.tex) | 1–141 |

从第 5 节[《贝塔混合比较与显式常数》](../../original/0272/build/sections/07-beta-mixture.tex)第 1 行及首段续译。其余模块见 [progress.json](../../progress.json) 的 `draft.pending`。仅作临时试编时，在仓库根目录运行以下命令。脚本在临时目录中补入未译的英文模块，核对标签和文献编号后清理试样。此目录暂不提供独立编译的成品。

~~~sh
python -c "import sys,json;sys.path.insert(0,'tools');import check;check.check_draft(json.load(open('paper_updates/progress.json',encoding='utf-8')))"
~~~

参见[校读与复核范围](../../qa/0272/notes.md)。
