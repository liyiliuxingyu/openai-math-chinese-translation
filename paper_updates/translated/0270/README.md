# 球面上的投影矩、球冠测度的正控制与 Riesz 估计（在译）

[英文原稿](../../original/0270/paper.pdf)共 29 页。[入口](main.tex)已译题名和摘要，[文献](references.tex)完整保留 15 条原始著录并附中文题名。第 1 节末尾比较三种估计的无编号表格已翻译。下表列出已译正文，行号取自英文源码。本文未计入全文篇数，也未收入合订本。

| 节 | 译文源码 | 英文行号 |
| --- | --- | --- |
| 1 | [sections/introduction.tex](sections/introduction.tex) | 1–207 |
| 2 | [sections/geometry-model.tex](sections/geometry-model.tex) | 1–327 |
| 3 | [sections/projection.tex](sections/projection.tex) | 1–544 |

从第 4 节[《球冠测度的正控制》](../../original/0270/build/sections/positive-caps.tex)第 1 行及首段续译。其余模块见 [progress.json](../../progress.json) 的 `draft.pending`。仅作临时试编时，在仓库根目录运行以下命令。脚本在临时目录中补入未译的英文模块，核对标签和文献编号后清理试样。此目录暂不提供独立编译的成品。

~~~sh
python -c "import sys,json;sys.path.insert(0,'tools');import check;check.check_draft(json.load(open('paper_updates/progress.json',encoding='utf-8')))"
~~~

参见[校读与复核范围](../../qa/0270/notes.md)。
