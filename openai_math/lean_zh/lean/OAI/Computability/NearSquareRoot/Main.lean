import OAI.Computability.NearSquareRoot.InterchangeROMUniform
import OAI.Computability.NearSquareRoot.SelectedCRTProcedure
import OAI.Computability.NearSquareRoot.SelectedKernelPermutation
import OAI.Computability.NearSquareRoot.SelectedWalshProcedure
import OAI.Computability.NearSquareRoot.UniformWorstCase
import OAI.Computability.IntegerMultiplication.Main
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 对数开销接近平方根量级的一致整数乘法算法

同一台有限字母表上的确定性多带机，将两个最高有效位在前的
无符号二进制串所表示的整数相乘。存在趋于零的函数 `δ`，使得
实际最坏情形下的步数至多为 `n * (1 + log n) ^ (1/2 + δ n)`。
访问空间界按截至停机时访问过的不同纸带与地址对的个数计算。

矩形交换器提供正、逆中国剩余定理（CRT）变换、傅里叶置换和
Walsh 变换的程序。CRT 搜索允许各轴长度为两两互素的奇数，
其中也可包含合数。生成的各程序共用同一个寄存器数上界。
一个固定的几何调度器在彼此隔离的工作区内运行这些程序，
并将成功的候选程序算得的乘积复制到输出带上。
`uniformMultiplicationSpec_iff_worstCase` 对每个正输入宽度，
在该宽度下的所有实际停机轨迹上取最大值。
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

open FixedCandidate FixedCandidate.CandidateParameters

/-- 所有正的额外指数都可用同一条物理转移规则、同一个时间函数
和同一个访问空间系数实现。对于正、反两个方向上以一元编码表示宽度的
CRT 任务凭据，次数取一的输入保护条件就已足够。 -/
theorem uniformMultiplication : UniformMultiplicationSpec := by
  obtain ⟨native⟩ := InterchangeROMFamily.exists_native_family
  apply uniform_of_procedures 1
  intro kind
  cases kind with
  | crt d => exact ⟨crtProcedure native 1 (by decide) d⟩
  | permutation d => exact permutationProcedure (selectedFiles native) 1 d
  | walsh d => exact walshProcedure native 1 d

/-- 定理 `thm:uniform-main`，其中最坏情形时间实际可达，且只用一个趋于零的
额外指数。输出宽度恰为输入宽度的两倍。 -/
theorem uniformIntegerMultiplication : UniformWorstCaseSpec :=
  uniformMultiplicationSpec_iff_worstCase.mp uniformMultiplication

end NearSquareRoot
end Computability
end OAI
