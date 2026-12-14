# 第 136 篇《六维情形的 Campana–Peternell 猜想》附录复算记录

2026 年 12 月 14 日（北京时间），在 Windows x64 本机两次执行英文原稿所附的精确算术证书。两次均启用 Python 断言，依次输出 `N done` 和 `pass`，退出码均为 0。复算范围仅限附录程序检查的第 5 节有限计算。

## 底本与程序

- 英文原稿为 OpenAI，*The Campana–Peternell conjecture in dimension six*，2026 年 9 月 25 日。
- 项目目录的基线提交为 `4eaee87548250b2682affda7d05d947c05554bae`。本次核对所用的英文仓库快照为 `0a7d702ba75db81ba09de7600adeefcd637588c1`，原稿见 [openai/math 中的论文目录](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-Campana-Peternell-conjecture-in-dimension-six-September-25-2026)。
- 该快照中此目录下的 15 个文件与项目清单的路径及 Git blob 编号全部一致。从本地原稿字节重算这 15 个编号，均相符。复算直接执行 `verification/verify.py`，与附录 `build/sections/08-certificate.tex` 中引入的程序相同。
- 程序 Git blob 为 `4d0593c0a70ea5f7eaa98681f09710b689ab79b7`，SHA-256 为 `b255503ec70345db0024dd52917f8a544132274442c23d2b864404f176faa7ac`。

## 环境与执行

使用 uv 0.13.14，指定原稿 `README.md` 要求的 Python 3.12.13、SymPy 1.14.0 和 NumPy 2.3.5。下列命令用于第二次复算，在英文论文目录内的 PowerShell 进程中执行。清除该进程的 `PYTHONOPTIMIZE` 后，在同一个解释器中打印版本和 `__debug__`，再按主程序方式运行原脚本。

```powershell
Remove-Item -LiteralPath Env:PYTHONOPTIMIZE -ErrorAction SilentlyContinue
uv run --no-project --python 3.12.13 --with sympy==1.14.0 --with numpy==2.3.5 python -u -c "import sys, sympy, numpy, runpy; print(sys.version, sympy.__version__, numpy.__version__, __debug__); runpy.run_path('verification/verify.py', run_name='__main__')"
Write-Output "exit=$LASTEXITCODE"
```

两次的解释器信息、程序输出与退出码记录一致。首行末尾的 `True` 表明断言已启用。首行与末行由运行命令记录，中间两行为证书程序的标准输出。

```text
3.12.13 (main, Aug  7 2026, 02:26:41) [MSC v.1944 64 bit (AMD64)] 1.14.0 2.3.5 True
N done
pass
exit=0
```

## 通过的程序检查

以下各项按原程序中的计算和断言整理。程序没有逐项打印矩阵及中间值。

### 矩阵恒等式与模素数的秩

按第 4 节的单项式顺序与递推式生成矩阵。用有理数精确检验 $AK=0$ 和 $NP=0$，将每个有理数的分母在模 $10007$ 下求逆后，通过核的维数核对下表中的秩。程序还用试除法检验了 $10007$ 的素性，并检查有符号 64 位整数点积的界 $6820\cdot10006^2=682818645520<2^{63}-1$。

| 矩阵 | 行数 | 列数 | 模 10007 的秩 |
| --- | ---: | ---: | ---: |
| $A$ | 1785 | 581 | 516 |
| $K$ | 581 | 65 | 65 |
| $P$ | 129 | 65 | 60 |
| $N$ | 69 | 129 | 69 |

### 有限域上的消元

在有限域上逐次合并切片。一次、二次、三次坐标数依次为 129、1140、6820，相应解空间维数为 60、163、6。程序对合并后的两级坐标检查了唯一性，并将最终得到的列向量逐一代入 120 个二重切片约束。有限域计算在原文论证中给出有理数上三次解空间维数的上界 6。

### 有理数上的代入

在有理数上检查三个乘积列向量所对应的双线性方程，以及三个稀疏列向量的全部二重切片约束。所选六阶子式为 $-16/5$。目标线性泛函 $32v_{0,(0,0,0)}-20v_{0,(0,0,1)}+3v_{0,(0,1,1)}$ 在这六列上均为零。原文对几何乘积向量代入归一化条件后，得到 $32-20u+3u^2=0$。

## 结论边界

两次运行采用同一份作者程序，确认了指定环境下的可重复性。复算没有独立实现消元算法，也没有独立验证第 4 节从几何条件推出矩阵关系的过程、后续几何分类、论文引用的外部定理或全文数学证明。中文翻译覆盖、公式对照与 PDF 版式另行核验。
