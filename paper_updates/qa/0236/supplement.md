# 第 236 篇来源与验证说明中译

## [论文说明](../../original/0236/README.md)

[任意布尔输出偏差下的 Hellinger 收缩](../../output/236_zh.pdf)

作者为 OpenAI，日期为 2026 年 9 月 24 日。请按[英文说明中的原始 BibTeX 条目](../../original/0236/README.md#citation)引用本文。

精确算术检查需要 Python 3.9 或更新版本、SymPy 1.14.0，以及支持带符号的 `__int128` 的 C++ 编译器，例如 GCC 或 Clang。运行时须启用断言，不要使用 Python 的 `-O` 选项，也不要设置 `PYTHONOPTIMIZE`。从英文论文目录运行以下命令。

~~~sh
verification_output="$(mktemp -d)"
python3 verification/verify_all.py --output-dir "$verification_output"
~~~

输出目录须为新目录或空目录。成功时退出码为零，最后打印 `PASS`，且该输出目录中的 `verification.json` 含有 `"status": "pass"`。运行器记录源文件散列、命令及各自的日志。它不安装依赖，也不访问网络。需要时可用 `--cxx clang++` 选用 Clang。

## [来源与定理的衔接](../../original/0236/SOURCE-LINEAGE.md)

《任意布尔输出偏差下的 Hellinger 收缩》，OpenAI，2026 年 9 月 24 日。

选定的研究底稿版本为 `c61bc00b45b94b47131e6ddb293d4ddede9ffa2f`，来源系列为 `results/hellinger-noise-contraction/build`。原始源文件仍予保留。完整的解析证明、十节内容、剖面数据、六个算术程序、运行器及依赖要求均已保留。为适配现有的可移植辅助程序，工作入口由 `paper.tex` 更名为 `main.tex`。

发布版补充了对历史工作和方法的致谢，依循 ABCJN 命题 1 在文中完整给出了通常的 Courtade–Kumar 推论，并加入可编辑的证明图。发布版还明确了校准边的定义域、保留下来的校准损失及重合节点处凹性论证的衔接条件。多项式、系数、细分深度、定理假设和证明机制均未削弱。数学程序、固定数据和运行器逐字节保持不变。证书 README 的文字删除了对一个缺失的历史运行目录的引用。

该定理不依赖其他文章。解析工具在本文中证明，有限算术作为证明的一部分提供。参考文献注明了问题的原始表述、先前的不等式、信息论蕴含关系以及所用方法的出处。文中没有声称布尔信息推论蕴含配套论文中的软信道定理。

原稿研读、文献证据、讨论、算术执行和最终审阅分别留有证据记录。历史档案和审阅状态均不作为证明前提。

## [精确算术验证](../../original/0236/verification/README.md)

需要 Python 3.9 或更新版本、SymPy 1.14.0，以及支持带符号的 `__int128` 和 C++17 的 C++ 编译器，例如 GCC 或 Clang。请保持 Python 断言启用，不要使用 `-O`、`-OO` 或 `PYTHONOPTIMIZE`。

### 运行

在英文论文的 `verification/` 目录下运行以下命令。

~~~sh
python3 -m pip install -r requirements.txt
python3 verify_all.py --output-dir verification-results
~~~

输出目录必须是新目录或空目录。省去 `--output-dir` 时，程序会在当前工作目录下新建一个名称唯一的目录。运行器默认使用 `CXX` 或 `c++`，可用 `--cxx clang++` 选择其他编译器。程序在临时存储区编译，所有检查均使用隔离的 Python 解释器运行。

### 文件

- `interval_certificate.cpp` 和 `profile_certificate.py` 提供有限标量证书和剖面证书。
- `central_band.py`、`intermediate_bias.py` 和 `large_bias.py` 负责三个偏差范围的精确核验。
- `profile_formula_audit.py` 使用 `data/profile_tables.txt` 核对公式与表格。
- `verify_all.py` 是运行器，`requirements.txt` 固定 SymPy 版本。
- `provenance.json` 保存每次运行所记录的来源及表格元数据。

### 输出及成功条件

所选目录中会生成 `verification.json`、各步骤的标准输出与标准错误日志，以及 `profile_formula_audit.results.json`。成功须同时满足退出码为 0、最后输出 `PASS`、`verification.json` 中有 `"status": "pass"`。若失败，请检查相应日志。

这些命令核对的是有限算术。将其与定理联系起来的解析论证由论文给出。

### [剖面表数据](../../original/0236/verification/data/profile_tables.md)

精确的数据表块见 [profile_tables.txt](../../original/0236/verification/data/profile_tables.txt)，由 `profile_formula_audit.py` 读取。运行方法见 [README.md](../../original/0236/verification/README.md)。

## 译库补充

在译库根目录运行 `python -X utf8 -I -B paper_updates/qa/0236/recheck.py` 可核对双语系数表、原件散列及既有运行记录。若已复算，将输出目录作为最后一个参数传入，即可再核对新运行的各步状态、标记和 17 组符号重构结果。无目录参数的检查不执行原文算术程序。

### 译者注与待核实事项

[来源说明](../../original/0236/SOURCE-LINEAGE.md)称数学程序、固定数据及运行器保留原有字节。[程序来源表](../../original/0236/verification/provenance.json)另列早期审查文件，前两个程序的 `byte_identical` 为真，另外四个为假。两份说明的比较基准可能不同。此次核对了六个现行文件与来源表的现行 SHA-256，以及各项所列两种散列是否相等。清单没有收录早期审查文件，尚不能核实具体修改内容。以上复算均针对发布稿随附的现行程序。
