# 精确高斯观测的局部化代价与信息增长（在译）

[英文原稿](../../original/0269/paper.pdf)共 93 页。[入口](main.tex)已译题名和摘要，[文献](references.tex)完整保留 15 条原始著录并附中文题名。第 1 节的表 1 所列两组共八种局部化方法及表注均已翻译。下表列出已译正文，行号取自英文源码。本文未计入全文篇数，也未收入合订本。

| 节 | 译文源码 | 英文行号 |
| --- | --- | --- |
| 1 | [sections/00-introduction.tex](sections/00-introduction.tex) | 1–252 |
| 2 | [sections/01-model-information.tex](sections/01-model-information.tex) | 1–273 |
| 3 | [sections/02-dyadic.tex](sections/02-dyadic.tex) | 1–576 |
| 4 | [sections/drafts/dyadic-entropy/maximum-score.tex](sections/drafts/dyadic-entropy/maximum-score.tex) | 1–522 |
| 5 | [sections/drafts/dyadic-entropy/finite-entropy.tex](sections/drafts/dyadic-entropy/finite-entropy.tex) | 1–578 |
| 6 | [sections/drafts/dyadic-entropy/bounded-density-splitting.tex](sections/drafts/dyadic-entropy/bounded-density-splitting.tex) | 1–546 |
| 7 | [sections/drafts/likelihood-truncation/likelihood-truncation.tex](sections/drafts/likelihood-truncation/likelihood-truncation.tex) | 1–712 |
| 8 | [sections/drafts/grid-side-projection/grid-entropy.tex](sections/drafts/grid-side-projection/grid-entropy.tex) | 1–522 |
| 9 | [sections/drafts/grid-side-projection/side-projection.tex](sections/drafts/grid-side-projection/side-projection.tex) | 1–569 |
| 10 | [sections/drafts/replica-localization/separated-tuples.tex](sections/drafts/replica-localization/separated-tuples.tex) | 1–843 |
| 11 | [sections/drafts/replica-localization/predecessor-span.tex](sections/drafts/replica-localization/predecessor-span.tex) | 1–798 |
| 12 | [sections/13-kernel-potential.tex](sections/13-kernel-potential.tex) | 1–436 |

从第 13 节[《所有尺度下的最大单元质量与体积倒数》](../../original/0269/build/sections/14-cell-correction.tex)第 1 行及首段续译。其余模块见 [progress.json](../../progress.json) 的 `draft.pending`。仅作临时试编时，在仓库根目录运行以下命令。脚本在临时目录中补入未译的英文模块，核对标签和文献编号后清理试样。此目录暂不提供独立编译的成品。

~~~sh
python -c "import sys,json;sys.path.insert(0,'tools');import check;check.check_draft(json.load(open('paper_updates/progress.json',encoding='utf-8')))"
~~~

参见[校读与复核范围](../../qa/0269/notes.md)。
