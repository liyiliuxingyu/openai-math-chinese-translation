# OpenAI Math 的 Lean 中文注释副本

[浏览源码](lean/) · [全部比较器入口](ENTRIES.md) · [论文与声明对照](BATCH-0001.md) · [逐文件校验记录](manifest.json) · [全库路径清单](paths.txt.gz)

底本为 [openai/math 的固定提交 0a7d702](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean)。全库共有 **211,642** 个 Lean 文件，其中 OAI 目录下 210,925 个，ComparatorChallenges 目录下 715 个，另有 OAI.lean 与 lakefile.lean。此处按源码路径分批提交，独立于论文正文的翻译进度。

## 进度

| 批次 | 本批范围 | 新增 Lean 文件 | 含中文译文的文件 | 翻译注释数 |
| --- | --- | ---: | ---: | ---: |
| [0001](BATCH-0001.md) | 第 712–748 篇及 VP 与 VNP 相关命题和证明入口、Lake 配置 | 101 | 90 | 814 |
| 0002 | [比较器目录](lean/ComparatorChallenges/)顶层剩余命题及配置 | 408 | 165 | 887 |
| 0003 | [OAI.lean](lean/OAI.lean) 及其余直接导入的模块 | 921 | 464 | 887 |
| 0004 | [CM 阿贝尔簇的 Hodge 猜想](lean/ComparatorChallenges/HodgeConjectureCMAbelianVarieties/)及配套模块 | 260 | 259 | 2,496 |
| 0005 | [比较器与成果清单](ENTRIES.md)引用的其余入口 | 99 | 56 | 177 |

已纳入 **1,789** 个文件，其中 1,034 个含中文译文，共译 **5,261** 处注释。另有 209,853 个待处理。754 个原文件没有注释，按原样收录。1 个文件仅含须原样保留的内容。注释按出现次数计，行注释逐条计，整段块注释计一条。许可、署名、纯公式和新增的译本标记均不计作译文。

## 如何阅读

- [ComparatorChallenges](lean/ComparatorChallenges/) 存放供比较器使用的命题及其配置。命题中的 `sorry` 等占位符由上游保留。可从[总索引](ENTRIES.md)进入证明模块。
- [OAI.lean](lean/OAI.lean) 直接导入的 928 个模块、全部 456 份比较器配置引用的入口和上游成果清单标出的 233 个声明文件均已收入。
- 文件路径、声明所在行号、标识符和证明脚本按底本保留。含译文的文件使用原有空行加注中文副本标记。无空行时，标记与已有行注释同行。原有许可和署名照录，见 [Apache 2.0 许可](lean/LICENSE) 和 [Hodge 项目的第三方归属声明](lean/ComparatorChallenges/HodgeConjectureCMAbelianVarieties/NOTICE)。
- 目前是逐批收入的源码副本，部分导入模块尚未收入。源文件核对不等于 Lean 内核验证。本批未运行 Lake 编译或 Comparator。

## 核对与接续

在本目录中用 Python 3.10 或更高版本运行。前三条命令无需联网。压缩清单解压后每行是一个相对 `lean/` 的 UTF-8 路径。CSV 的待处理项留空注释数，避免将未检查文件误作没有注释的文件。

```sh
python3 -m unittest
python3 verify.py
python3 inventory.py --next 20
python3 inventory.py --csv /tmp/lean-progress.csv
```

有包含底本提交的上游 Git 仓库时，可以复查所有路径及已收入文件。下列命令中的路径须换成本地仓库路径。支持裸仓库，部分克隆在读取缺失对象时可能联网。

```sh
python3 inventory.py --upstream /path/to/math --next 0
python3 verify.py --upstream /path/to/math
```

程序逐文件核对上游 Git 对象、本地 SHA-256、去除译本标记后的非注释文本、注释边界及换行数，并检查反引号片段、美元符号内的公式及链接。遇到特殊语法须另行对照底本复核。校验不能判定数学译意是否正确。

## 在完整源码中使用

```sh
python3 prepare.py /path/to/new-math-zh
```

这个可选步骤会在一个新目录检出锁定版本的完整 Lean 源码，下载量较大。也可用 `--upstream` 指向已有上游仓库的绝对路径。脚本先核对译本，再覆盖新目录中已有译文的文件。未收入的模块沿用上游原文。工具链见 [lean-toolchain](lean/lean-toolchain)，依赖版本见 [lake-manifest.json](lean/lake-manifest.json)。脚本不安装依赖或执行编译。参见 [上游构建说明](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/README.md)。
