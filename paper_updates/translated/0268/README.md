# 高斯回归中的后验副本与条件信息（在译）

[英文原稿](../../original/0268/paper.pdf)共 60 页。[入口](main.tex)已译题名和摘要，[文献](references.tex)完整保留 19 条原始著录并附中文题名。第 1 节的表 1 所列五种比较方法及表注均已翻译。下表列出已译正文，行号取自英文源码。本文未计入全文篇数，也未收入合订本。

| 节 | 译文源码 | 英文行号 |
| --- | --- | --- |
| 1 | [sections/00-introduction.tex](sections/00-introduction.tex) | 1–241 |
| 2 | [sections/01-model-endpoint.tex](sections/01-model-endpoint.tex) | 1–445 |
| 3 | [sections/02-replicas.tex](sections/02-replicas.tex) | 1–498 |
| 4 | [sections/03-gaussian.tex](sections/03-gaussian.tex) | 1–284 |
| 5 | [sections/04-distance-bins.tex](sections/04-distance-bins.tex) | 1–355 |
| 6 | [sections/08-streaming.tex](sections/08-streaming.tex) | 1–220 |
| 7 | [sections/05-haar.tex](sections/05-haar.tex) | 1–795 |
| 8 | [sections/06-synthetic.tex](sections/06-synthetic.tex) | 1–610 |

从第 9 节[《Stiefel 关联与条件分块信息量》](../../original/0268/build/sections/07-incidence.tex)第 1 行及首段续译。其余模块见 [progress.json](../../progress.json) 的 `draft.pending`。仅作临时试编时，在仓库根目录运行以下命令。脚本在临时目录中补入未译的英文模块，核对标签和文献编号后清理试样。此目录暂不提供独立编译的成品。

~~~sh
python -c "import sys,json;sys.path.insert(0,'tools');import check;check.check_draft(json.load(open('paper_updates/progress.json',encoding='utf-8')))"
~~~

参见[校读与复核范围](../../qa/0268/notes.md)。
