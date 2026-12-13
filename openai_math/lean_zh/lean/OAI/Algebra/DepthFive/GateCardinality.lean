import OAI.Algebra.DepthFive.Basic
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

namespace Problem335

/-- 将分块电路实例化后所用的规模数值估计。 -/
theorem circuitSize_le_block_bound {K : Type*} [CommSemiring K] {n r t : ℕ}
    (c : Depth5Circuit K n)
    (hleaf : c.leafCount ≤ n ^ 3)
    (hbottom : c.bottomCount ≤ n ^ 3)
    (hlower : c.lowerCount ≤ r * n ^ (t + 1))
    (hmiddle : c.middleCount ≤ r * n ^ 2)
    (hupper : c.upperCount ≤ n ^ (r - 1)) :
    circuitSize c ≤ 2 * n ^ 3 + r * n ^ 2 + r * n ^ (t + 1) +
      n ^ (r - 1) + 1 := by
  unfold circuitSize
  omega

/-- 将分块计数结果特化为精确的门数上界。 -/
theorem circuitSize_le_upperGateBound {K : Type*} [CommSemiring K] {n : ℕ}
    (c : Depth5Circuit K n)
    (hleaf : c.leafCount ≤ n ^ 3)
    (hbottom : c.bottomCount ≤ n ^ 3)
    (hlower : c.lowerCount ≤ ceilDiv n (ceilSqrt n) * n ^ (ceilSqrt n + 1))
    (hmiddle : c.middleCount ≤ ceilDiv n (ceilSqrt n) * n ^ 2)
    (hupper : c.upperCount ≤ n ^ (ceilDiv n (ceilSqrt n) - 1)) :
    circuitSize c ≤ upperGateBound n := by
  exact circuitSize_le_block_bound c hleaf hbottom hlower hmiddle hupper

end Problem335

end OAI
