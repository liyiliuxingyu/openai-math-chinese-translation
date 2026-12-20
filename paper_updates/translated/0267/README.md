# 无噪声高斯回归中的存储量与精度（在译）

[英文原稿](../../original/0267/paper.pdf)共 42 页。[入口](main.tex)已译题名和摘要，[文献](references.tex)完整保留 17 条原始著录并附中文题名。[图 1](figures/block-scaling.tex)的六个节点与图注均已翻译。下表列出已译正文，行号取自英文源码。本文未计入全文篇数，也未收入合订本。

| 节 | 译文源码 | 英文行号 |
| --- | --- | --- |
| 1 | [sections/introduction.tex](sections/introduction.tex) | 1–294 |
| 2 | [sections/local-mass.tex](sections/local-mass.tex) | 1–76 |
| 3 | [sections/projection.tex](sections/projection.tex) | 1–426 |
| 4 | [sections/blocks.tex](sections/blocks.tex) | 1–103 |
| 5 | [sections/streaming.tex](sections/streaming.tex) | 1–340 |
| 6 | [sections/endpoint.tex](sections/endpoint.tex) | 1–138 |
| 7 | [sections/alternative-selection.tex](sections/alternative-selection.tex) | 1–75 |
| 8 | [sections/cube-application.tex](sections/cube-application.tex) | 1–438 |
| 附录 A | [sections/density-variants.tex](sections/density-variants.tex) | 1–364 |

从附录 B[《系数递推与支集的其他取法》](../../original/0267/build/sections/ellipsoid-variants.tex)第 1 行及首段续译。其余模块见 [progress.json](../../progress.json) 的 `draft.pending`。仅作临时试编时，在仓库根目录运行以下命令。脚本在临时目录中补入未译的英文模块，核对标签和文献编号后清理试样。此目录暂不提供独立编译的成品。

~~~sh
python -c "import sys,json;sys.path.insert(0,'tools');import check;check.check_draft(json.load(open('paper_updates/progress.json',encoding='utf-8')))"
~~~

参见[校读与复核范围](../../qa/0267/notes.md)。
