# 大参数下标准映射的正度量熵（在译）

[英文原稿](../../original/0279/paper.pdf)共 45 页。[入口](main.tex)已译题名和摘要，[图 1](sections/cancellation.tex)及[图 2](figures/bridge-sweep.tex)均保留可编辑的 TikZ 源码，已译图内文字与图注。图 3 随末个源码模块处理。[文献](references.tex)完整保留 17 条原始著录并附中文题名。下表列出已译正文，行号取自英文源码。本文未计入全文篇数，也未收入合订本。

| 节 | 译文源码 | 英文行号 |
| --- | --- | --- |
| 1 | [sections/introduction.tex](sections/introduction.tex) | 1–191 |
| 2 | [sections/setup.tex](sections/setup.tex) | 1–127 |
| 3 | [sections/cancellation.tex](sections/cancellation.tex) | 1–472 |
| 4 | [sections/local-scarcity.tex](sections/local-scarcity.tex) | 1–553 |

从第 5 节[《跨越快速桥的乘积估计》](../../original/0279/build/sections/bridge.tex)第 1 行及首段续译。其余模块见 [progress.json](../../progress.json) 的 `draft.pending`。仅作临时试编时，在仓库根目录运行以下命令。脚本在临时目录中补入未译的英文模块，核对标签和文献编号后清理试样。此目录暂不提供独立编译的成品。

~~~sh
python -c "import sys,json;sys.path.insert(0,'tools');import check;check.check_draft(json.load(open('paper_updates/progress.json',encoding='utf-8')))"
~~~

参见[校读与复核范围](../../qa/0279/notes.md)。
