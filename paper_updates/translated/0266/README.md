# 良态对数凹采样的次多项式查询复杂度（在译）

[英文原稿](../../original/0266/article.pdf)共 55 页。[入口](main.tex)已译题名和摘要，[文献](references.tex)完整保留 23 条原始著录并附中文题名。两个[插图文件](figures/)已处理，图 1 的图注随第 4 节正文翻译。下表列出已译正文，行号取自英文源码。本文未计入全文篇数，也未收入合订本。

| 节 | 译文源码 | 英文行号 |
| --- | --- | --- |
| 1 | [sections/introduction.tex](sections/introduction.tex) | 1–269 |
| 2 | [sections/preliminaries.tex](sections/preliminaries.tex) | 1–275 |
| 3 | [sections/jets.tex](sections/jets.tex) | 1–317 |
| 4 | [sections/divergence.tex](sections/divergence.tex) | 1–535 |
| 5 | [sections/centering.tex](sections/centering.tex) | 1–414 |
| 6 | [sections/numerics.tex](sections/numerics.tex) | 1–779 |
| 7 | [sections/implementation.tex](sections/implementation.tex) | 1–729 |

从第 8 节[《从带噪条件样本到目标分布》](../../original/0266/build/sections/sampling.tex)第 1 行及首段续译。其余模块见 [progress.json](../../progress.json) 的 `draft.pending`。仅作临时试编时，在仓库根目录运行以下命令。脚本在临时目录中补入未译的英文模块，核对标签和文献编号后清理试样。此目录暂不提供独立编译的成品。

~~~sh
python -c "import sys,json;sys.path.insert(0,'tools');import check;check.check_draft(json.load(open('paper_updates/progress.json',encoding='utf-8')))"
~~~

参见[校读与复核范围](../../qa/0266/notes.md)。
