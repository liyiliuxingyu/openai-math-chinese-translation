import OAI.Computability.MultitapeWeakETH.CoarseTrace
import OAI.Computability.MultitapeWeakETH.Reduction
import OAI.Computability.MultitapeWeakETH.MiddleDecision
import OAI.Computability.MultitapeWeakETH.FieldLower
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 弱指数时间假设（弱 ETH）下的多带机整数乘法

`Price` 中的假设 `WeakETH` 排除了以下可能性：以变量数衡量规模时，
3-SAT 的确定性算法能在时间界的指数上取得幂次改进。
在此假设下，`MiddleDecision` 中的算法给出 `PriceZero`。
随后，部分表的界与纸带计算的粗粒度轨迹一起推出
`Machine` 中的 `MainStatement`。

对每台机器，若在均匀抽取的输入对上成功概率至少为 2^(-n/100)，
则所给截止时间必为 Ω(n√log n)。对乘积的低 n 位，随机机器
最多可以算错 n/100 位。可靠的非确定性机器
只要接受并给出输出，就必须准确写出这些位。

配套模块 `NearRoot` 将此界与一致乘法算法结合起来，
确定了可达指数的下确界。
-/

namespace OAI.Computability.MultitapeWeakETH

/-- 由特征零情形下的 Price 二择一结论可推出纸带机的时间下界。 -/
theorem main_of_price (price : PriceZero) : MainStatement :=
  main_of_tables coarseTraceBound (partialTableBound_of_field (fieldTableBound_of_price price))

/-- 对每台固定的机器，随机情形和可靠的非确定性情形下的下界
对所有充分大的输入长度和所有截止时间一致成立。 -/
theorem main_of_weakETH (weak : WeakETH) : MainStatement :=
  main_of_price (price_of_variable_weakETH weak)

end OAI.Computability.MultitapeWeakETH
