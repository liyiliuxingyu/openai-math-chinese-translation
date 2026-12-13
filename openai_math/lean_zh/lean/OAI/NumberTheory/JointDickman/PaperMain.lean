import OAI.NumberTheory.JointDickman.UnconditionalMain
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

/-! # 相邻整数的联合 Dickman 分布律 -/

namespace JointDickmanPaper

open Filter JointDickman
open scoped Topology

/-- 定理 1。通常自然密度，两个阈值均以 `n` 为基准。 -/
theorem joint_law (a b : ℝ) (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1) :
    Tendsto (realDensity (fun n =>
      (n.maxPrimeFac : ℝ) ≤ (n : ℝ) ^ a ∧ ((n + 1).maxPrimeFac : ℝ) ≤ (n : ℝ) ^ b))
      atTop (𝓝 (Erdos970.NumberTheoryLean.Dickman.rho (1 / a) *
        Erdos970.NumberTheoryLean.Dickman.rho (1 / b))) :=
  jointDickmanLaw_unconditional a b ha ha1 hb hb1

/-- 推论 2。严格递增排列的自然密度为二分之一。 -/
theorem increasing_order :
    Tendsto (realDensity (fun n => n.maxPrimeFac < (n + 1).maxPrimeFac))
      atTop (𝓝 (1 / 2)) :=
  increasingOrderLaw_unconditional

/-- 反向严格排列的自然密度也为二分之一。 -/
theorem decreasing_order :
    Tendsto (realDensity (fun n => (n + 1).maxPrimeFac < n.maxPrimeFac))
      atTop (𝓝 (1 / 2)) :=
  decreasingOrderLaw_unconditional

end JointDickmanPaper

end OAI
