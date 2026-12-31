# 中文全译工程的校验和恢复

以 [progress.json](paper_updates/progress.json) 和 [逐篇清单](paper_updates/catalogue-821.csv) 为准。旧的 openai_math/handoff_state.json 只记载第 112 篇时的状态。VP 旧稿、独立附稿和同题异版各自登记。第 712–748 篇和新增的第 749–821 篇全部列入全文计划。每次变更同步 748、752、756、764 篇视图及最新目录的状态，原编号不变。

## 篇号与篇数

按 `progress.json` 的 `next_index` 接续。暂未翻译的篇号列于 `deferred_indices`，仍留在目录和剩余篇数内。仅统计基线 112 篇和 `papers` 中实际收录的稿件。合订本标题、文件名和书签按实际篇号生成，缺号处另起一段。续作包和发行标签取最后收录的篇号，标签另带提交号。合订本页码在缺号处仍然连续。

`priority_batches` 允许提前处理新稿。每组的 `before` 是原断点，`order` 是提到该断点之前的完整篇号序列。先从原队列移走这些篇号，再在原断点处插入，其他篇目顺序不变。`papers` 必须是该队列的前缀，`next_index` 必须紧接此前缀。已刊稿件的页码按收录顺序累计，目录、合订本文件名和标题仍按篇号归并区间。旧目录不计入其后新增的稿件。一般底本为 `source_commit`，后续增补和换版稿按各自 `qa/篇号/source_provenance.json` 中的提交核对。

运行 `python paper_updates/test_binding.py` 检查缺号、优先次序、回到原断点及计数规则。`verify.py` 核对逐篇目录与发布记录。若补入早先保留的编号，须按篇号重新排序，重算后续页码、书签及各项摘要，并从暂未翻译清单移除该编号。

## 接续翻译

1. 对照 main 和未合并的 PR。新建分支，从 next_source 的 next_line 开始，核对 next-编号.json 中的 Git 对象。按主文件的输入顺序保留全部原稿与译文，更新 [术语表](paper_updates/glossary.tsv)。
2. 逐段独立校读，按篇记录原稿疑点、图表和文献译名。中文使用 ctexart，至少编译三次，引用与目录须收敛。渲染每一页，核对跳转和页边界。人工审校及数值复算须另记范围。编译和公式比对不能证明定理。
3. 将单行本、可编辑文件、结构记录和校读报告归档。先从第 112 篇基线重建并逐页校验，再更新逐篇页码、报告、两级说明、清单及 SHA256SUMS。未完成的章节只记录断点，不计入全文数字。不同 TeX 环境的 PDF 字节可能不同，已发布文件的摘要以对应版本为准。
4. 推送并发起 PR，等待校验，合并后复核主分支、发布页及下一篇原稿。无需在仓库写入凭据。

## 在仓库根目录检查

使用 Python 3.12、TeX Live（XeLaTeX、pdfLaTeX、ctex、Fandol）及 PyMuPDF 1.26.6。Windows 运行时启用 Python UTF-8 模式。命令在干净检出中执行，重建目标应尚不存在。

~~~sh
python tools/test_structure.py
python tools/test_upstream.py
python tools/source_plan.py
python tools/sources_dec25.py
python tools/test_sources_dec25.py
python tools/sources_dec31.py
python tools/test_sources_dec31.py
python tools/check.py
python tools/upstream.py
(cd openai_math/lean_zh && python -m unittest && python verify.py && python check_batch.py && python entries.py && python compilation.py && python inventory.py --next 10)
python paper_updates/combine.py
mkdir -p runtime/release
cp paper_updates/runtime/OpenAI-math-001-*-zh.{pdf,json} runtime/release/
python tools/package.py
~~~

[工作流](.github/workflows/translation.yml) 对分支推送和 PR 执行构建。第 128 篇起逐篇重编中英文并核对结构、标签和文献编号。在译稿按 progress.json 的 draft 字段单独核验，未译部分只在临时目录引用原文试编，不能发布混排样张。全文入库时移除 draft 字段并用完整模式重做检查。早期各篇采用存档构建证据，第 113 篇起复核文件摘要。合订本逐页比对文本、尺寸、链接及书签。每日上午 05:26（北京时间）检查上游路径、题名和 Git 对象，结果见 upstream 构件。发现新增、撤列、同题或修订时保留旧版，人工核对后再调整计划。2026-12-14 实测上游 0a7d702，目录 748 篇，另列 VP，未发现相对于扩充版的变更。2026-12-16 复核 d8a83e9，新增四篇，原有稿件的文件无改动。见[首轮增量](paper_updates/upstream-2026-12-16.json)。2026-12-20 复核 25d68c0，按路径、题名和对象号排除重列及改版，新增四篇。见[第二轮增量](paper_updates/upstream-2026-12-20.json)。2026-12-27 复核 0364b3e，新增 8 篇，按第 387 组的目录顺序追加编号。第 753 篇的新旧版须分别处理。见[本次增量](paper_updates/upstream-2026-12-27.json)和[原稿定位表](paper_updates/plan-757-764.md)。根目录的总览单独跟踪。

2026-12-31 复核 a2bbc6f，新增 57 篇。见[增量](paper_updates/upstream-2026-12-31.json)和[定位表](paper_updates/plan-765-821.md)。有两次上游提交时运行 `python tools/sources_dec31.py --upstream ../en`，重读原稿及其余新增材料、比较 PDF 书签数量与页数、重建行号表并核对完整 Lean 文件树。日常流程核对存档与回归测试。嵌套稿件按最近一层有在列 PDF 的目录归属，公共指南改动在 other_changed_blobs 单列。

如有包含 25d68c0 和 0364b3e 的上游 Git 仓库，运行 `python tools/sources_dec25.py --upstream ../en`，复核两版在列论文的路径、题名、PDF 对象及其余文件差异，并重读本次新增和修订的原稿。各份定位表使用登记时的上游提交。更新在列目录后，仍须同步较早视图的中文题名、实际状态与接续位置，保留其原链接。

Lean 常规检查覆盖已登记副本去除注释后的摘要，第 0011 批起附带原件的批次还逐项比较。常规检查在锁定工具链及 mathlib 下编译 RootAlias 和各批次中列入工作流 targets 的选定模块（包括 BasisInteriorWitness、CommonChartPointEquality、FactorThroughConstants），按依赖顺序生成临时 olean 文件。每次以对应提交的 Actions 作业摘要为准。每周日北京时间 04:10 或手动勾选 build_batch 时，工作流检出完整上游 Lean 目录，对照所有原件并构建最近三个编号批次的目标。局部构建结果不计作全库通过。本机在非锁定版本 4.37.0-rc2 上单独编译过 RootAlias，第 0011–0013 批的 34 个模块在入库前均未完成锁定版编译，后续实测和逐项摘要见[编译记录](openai_math/lean_zh/validation/)，逐批记录见 [批次清单](openai_math/lean_zh/batches/)。工具链及依赖见 [lean-toolchain](openai_math/lean_zh/lean/lean-toolchain) 和 [lake-manifest.json](openai_math/lean_zh/lean/lake-manifest.json)。

不同提交分别执行检查。下载依赖时 apt 设置连接超时并重试，安装 TeX 的步骤限时 22 分钟。默认源更新超过 90 秒、预下载超过 240 秒或任一命令失败时，用 [tex_mirror.py](tools/tex_mirror.py) 复制系统的 list 和 deb822 软件源配置，在临时副本中将 Azure 地址及运行器默认镜像列表地址换为 Ubuntu 主站，保留原签名检查后重试。只在下载阶段切换镜像。若下载异常，可在 Actions 中重跑失败作业。主分支推送通过常规检查后，发布任务串行核对当前 main，仅为仍是分支最新版本的提交创建独立标签及 Release。被后续提交取代的版本保留通过检查的构件，跳过发布。仅该任务需要写权限。发布包包含合订本、该次重建的检查记录、续作 ZIP 和摘要。ZIP 略去可再生缓存、历史合订本和会话存档。按 SOURCE_COMMIT.txt 的提交从公开仓库补取 openai_math/output 中的第 112 篇合订本即可重建，基线 SHA-256 见 progress.json。旧原件及历史工程可从同一提交恢复。不要以本地重建摘要覆盖旧发布记录。


### 逐文件核对续作包

打包时读取当前提交的文件树并核对 ZIP 内每个文件的 Git 对象，包括 Lean 注释副本、工具和工作流。另核对来源标记、ZIP 的 CRC 和论文清单中的 SHA-256。已下载发行版可在持有对应提交的中文仓库根目录运行以下命令，提交号取自该发行标签指向的提交。未提交的改动不会改写用于比对的文件树。

~~~sh
python tools/resumepack.py resume-758.zip --compare-git b8c4473543238015755035603e623e3de2e914f7
~~~

2026 年 12 月 30 日下载了以下四个公开发行包，核对标签、资产摘要、包内提交号和全部文件。表中的 Git 文件数不含生成的 SOURCE_COMMIT.txt，论文清单是其中按 SHA-256 再次核对的子集。

| 第几篇追加后 | Git 文件数 | 论文清单文件数 | 续作 ZIP 的 SHA-256 |
| --- | ---: | ---: | --- |
| [763](https://github.com/liyiliuxingyu/openai-math-chinese-translation/releases/tag/zh-763-5a08d9bf2f90) | 23,166 | 7,570 | `a2c2026630bdab33e294ec21d34d4fc965b2bba104da6d1ea497119d18214172` |
| [764](https://github.com/liyiliuxingyu/openai-math-chinese-translation/releases/tag/zh-764-fa3c4f125c0d) | 23,345 | 7,585 | `a49f95e9ad26c6bc538dcbb3c5d96b32084ea929715da5c6b06be8aa6a05926f` |
| [761](https://github.com/liyiliuxingyu/openai-math-chinese-translation/releases/tag/zh-761-63b9fe58c7be) | 23,524 | 7,600 | `6385c48cbecea1f6bc101ac786046e556f1b694a70358f8d73f7d6fbbbb87cb8` |
| [758](https://github.com/liyiliuxingyu/openai-math-chinese-translation/releases/tag/zh-758-b8c447354323) | 23,704 | 7,615 | `02e3d792940d5d1f6bced2de479c59a88f7cf1e9add54b39f442dd2ea16603d8` |

### 数学符号的复制与检索

XeLaTeX 输出有时缺少数学扩展字体的 ToUnicode 表。运行 `python tools/cmex.py 输入.pdf 输出.pdf` 可在独立副本中补表。工具会检查 CMEX10 的内置编码或 Latin Modern 数学扩展字体子集的实际字形名、编号和字宽，保留已有映射，并逐页核对图像、链接和书签。字形对应关系用 TeX Live 的 lm-mathex.enc 和 glyphtounicode-cmex.tex 复核。组合符号按字体的组成字形映射，完整公式请以随附的 LaTeX 为准。已发布的 PDF 按原摘要保留。

### 第 758 篇的交叉引用类型

英文原稿有六种环境与 theorem 共用计数器。在 GitHub 的 Ubuntu 构建中，cleveref 曾将其中 421 条辅助标签都记成 theorem。例子是定义 15.7、引理 15.15 和命题 20.4，编号相同但类型丢失。可对照[原文](paper_updates/original/0758/paper.pdf)第 128、138、176 页。

仅对 SHA-256 完全相符的英文主文件，[编译入口](tools/check.py)在临时副本中从原文的 newtheorem 声明取出环境名，逐个显式设置局部 crefalias。仓库中的原稿、译稿和 PDF 均保持原样。两次编译得到的标签和文献键值仍须逐项相同。另将两张表按键排序，以无额外空白的 UTF-8 JSON 序列化，核对未添加别名的英文原稿在 TeX Live 2026 上生成的摘要。这样即使两版同时丢失类型也会报错。修改本篇底本时须重新核对英文原版、重编本和中文稿的全部标签与引用。

## 上游换版和 Lean 入口

巡检同时记录上游 Lean 目录树、总览源码和 PDF 以及版本说明的 Git 对象。Lean 树号改变时，先在只读上游仓库中逐路径比较新旧提交，再更新清单。不得把尚未核对的修订稿标为已译。已译路径发生变化时，保留原件、译注和原批次的校验记录，单独核对新版本的非注释内容并重做编译检查。旧批次的验证结果仅对应当时的文件和环境。

进入 `openai_math/lean_zh` 后可运行 `python entries.py --write`，根据锁定的配置和 `lean/formalization.yaml` 重建比较器入口索引。例行检查只读。脚本要求配置指向的命题、解答和清单列出的声明文件都存在且摘要相符，并逐条核对清单中的定理名。索引本身不检验 Lean 证明。

## 续作 ZIP 的核对及旧包补全

第 242 篇英文原稿随附的 PGF 源文件位于 [tex/runtime](paper_updates/original/0242/build/tex/runtime/) 中。旧打包脚本把同名目录当作缓存。第 250 版解包实测缺少这 55 个文件，共 999,829 字节，其他 4,696 项与该版清单相符。Git 中的原件和已生成的 PDF 不受影响。第 242–250 版沿用此筛选规则。建议使用第 251 版起的最新包。新流程仅排除工程输出目录，写包后会核对 Git 文件清单、提交号、全部 ZIP 条目和包内的 paper_updates/SHA256SUMS，缺项或不一致都会阻止发布。

如需精确复原旧进度，先按原发布页的 SHA256SUMS 核对下载文件。在含有本脚本及上述原件的中文仓库中执行以下命令，替换相应篇号。

~~~sh
python tools/resumepack.py resume-250.zip --repair-to restored-250.zip
python tools/resumepack.py restored-250.zip
~~~

修复只向一个新文件追加清单指定且摘要匹配的 55 个文件，不覆盖输入和已有输出，也不解压执行任何程序。新包的 SHA-256 由命令另行打印，历史发布页上的摘要只对应原下载文件。完整包直接用第二条命令核验即可。第 112 篇基线仍按上文从对应提交取得。

## 工作站定时接续

GitHub Actions 在 GitHub 上执行检查和发布。翻译及分节校读由有授权的工作站接续。当前接续任务按每小时一次设置，工作站须可用且有执行额度。换设备时可在新会话中用以下任务说明恢复相同的定时任务，避免两台设备同时写入同一批次。

> 从公开中文仓库的 main、未合并 PR 和进度清单恢复。先处理上一轮校验、合并或发布中断，再核对上游的原稿路径、题名和 Git 对象变化。按本文件执行逐句全译、独立校读、编译、逐页检查、合订、校验、分支提交、PR、通过后合并及发布复核。另按 Lean 清单分批翻译注释，保留原始代码，仅标记实际验证范围。提交明确的下一起点，未完成部分不得计入全文。持续处理扩充目录、旧稿、独立附稿、新增修订和 Lean 全库。全部翻译、校验及发布事项完成时停止翻译接续任务，保留 GitHub 的上游巡检。遵守项目授权范围，只写入中文仓库，不强推，不删除历史，不在文件中保存凭据。

### 第 182 篇的区间证书

PR 检查会复核留存记录中四份数学源码和四份计算源码的 SHA-256。原件或核对程序变化时，另在 Linux 上调用未修改的原始 C++ 入口。手动运行 Translation checks 也可复算。使用 C++17、Boost.Multiprecision、OpenMP 和上游指定的 32 线程环境变量。作业检查六个阶段、网格、终止标记、回执和留存的 22 对整数，上传回执和日志。未触发完整计算的作业只能证明静态核对通过。复算不验证论文的分析推导。

~~~sh
python3 -I -B tools/certificate182.py --run /tmp/new-certificate-182
~~~

输出目录必须是新路径。

### 第 215、216、218 篇的有限计算

推送或 PR 触发的 papers 作业会核对第 215 篇两个清单、三条散列和中英文长表的 52 个系数。在临时副本中排除译库生成的 build/main.bbl，执行上游清单检查，再复算矩形情形的三项有理数结果，与原件逐字节比对。第 216 篇按指定的 mpmath 1.3.0 在新目录中运行两种 80 位区间计算，分别要求 13 项全部为真。另检查显式数组、隐式零、TSV 遍历次序和表中舍入界。第 218 篇独立复算两个网络的有限参数和八步运算样例。

第 215 篇原件有改动的 PR 或手动触发的工作流还会在 Linux 上运行 certificate-215。依照[原稿说明](paper_updates/original/0215/README.md)启用 C++17、GMP 和未定义行为检测，重新生成两张整数系数坐标图，再运行补充算术检查。合并前要检查两条命令均成功并查看作业回执。作业跳过、超时或仅通过输入清单检查均不算复算成功。以上检查不证明张量构造、极限或算法渐近界。

### 编译进程与第 236 篇精确算术

本地运行 `python tools/check.py` 默认逐篇处理。环境变量 `MATH_TEX_JOBS` 可设为 1 至 8。常规 CI 使用 3 个独立进程，每篇各用临时目录，避免多线程共享 PDF 对象。所有从第 128 篇起的完整稿都要重新编译。任一篇失败会报告篇号并使作业失败。合订本按进度表中实际收录的顺序生成。

`certificate-236` 在提交、PR 和手动运行时都核对中英文参数组、系数表及原版验证程序散列。变更第 236 篇原稿、译稿、核验目录或手动触发工作流时，还在独立 Python 环境中重跑 C++ 与 Python 的六个有限算术程序，逐步核查退出码、成功标记及重构的 17 组参数。发布依赖此作业通过。仅通过输入核对不算重新执行了算术程序。参见[复算入口](paper_updates/qa/0236/supplement.md)及[验证范围](paper_updates/qa/0236/notes.md)。

[Lean 编译汇总](openai_math/lean_zh/compilation.py)只汇总有成功作业记录且路径及译文 SHA-256 相符的文件。入库周检时，在固定提交上核对命令行目标、工具链、依赖、上游提交和译文对象。另按日志中明确出现的 Built 条目核对编译的依赖模块，旧版摘要只归入历史。汇总脚本和去注释比较均不代替编译。

### GitHub Actions 依赖

工作流按完整提交号固定四项依赖。升级时，核对发行标签指向的提交、该提交中 `action.yml` 的运行时和输入参数，同步更新下表与工作流中的版本注释。下表所列版本使用 Node.js 24。运行 `python tools/check_workflow.py` 可离线核对提交号、版本注释和发行链接的一致性。该检查不访问网络。上传的 `verified-books` 只供同一次主分支构建的发行作业使用，下载后仍须逐项核对 SHA-256。

| 操作及官方发行说明 | 固定提交 |
| --- | --- |
| [actions/checkout v7.0.1](https://github.com/actions/checkout/releases/tag/v7.0.1) | `3d3c42e5aac5ba805825da76410c181273ba90b1` |
| [actions/download-artifact v8.0.2](https://github.com/actions/download-artifact/releases/tag/v8.0.2) | `9000827ccba6bdab643e8b6fd33ac0654aef8333` |
| [actions/upload-artifact v7.0.2](https://github.com/actions/upload-artifact/releases/tag/v7.0.2) | `cf430e030ddbb5b0abf93d22962f4752f3646cd9` |
| [actions/setup-python v7.1.0](https://github.com/actions/setup-python/releases/tag/v7.1.0) | `6d4fd22b20465ccc0f7354476588e8df7c9ca0e0` |
