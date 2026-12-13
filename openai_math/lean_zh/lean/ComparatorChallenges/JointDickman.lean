import Mathlib
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

/-! # 相邻整数的联合 Dickman 分布律 -/

namespace Erdos970.NumberTheoryLean.DelayConstruction

noncomputable def kernel (f : ℝ → ℝ) (t : ℝ) : ℝ := f (t - 1) / max 1 t

noncomputable def stepApprox (σ : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | n + 1 => fun u => 1 + σ * ∫ t in (1 : ℝ)..max 1 u, kernel (stepApprox σ n) t

noncomputable def delay (σ u : ℝ) : ℝ := stepApprox σ ⌈u⌉₊ u

end Erdos970.NumberTheoryLean.DelayConstruction

namespace Erdos970.NumberTheoryLean.Dickman

/-- 用连续的时滞方程构造 Dickman 函数。 -/
noncomputable def rho : ℝ → ℝ := DelayConstruction.delay (-1)

end Erdos970.NumberTheoryLean.Dickman

namespace JointDickman

noncomputable def empiricalCount (P : ℕ → Prop) (N : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 2 N).filter P).card

/-- 在 `2 ≤ n ≤ X` 上以实数右端点归一化的通常自然密度。 -/
noncomputable def realDensity (P : ℕ → Prop) (X : ℝ) : ℝ :=
  (empiricalCount P ⌊X⌋₊ : ℝ) / X

end JointDickman

namespace JointDickmanPaper

open Filter JointDickman
open scoped Topology

/-- 定理 1。通常自然密度，两个阈值均以 `n` 为基准。 -/
theorem joint_law (a b : ℝ) (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1) :
    Tendsto (realDensity (fun n =>
      (n.maxPrimeFac : ℝ) ≤ (n : ℝ) ^ a ∧ ((n + 1).maxPrimeFac : ℝ) ≤ (n : ℝ) ^ b))
      atTop (𝓝 (Erdos970.NumberTheoryLean.Dickman.rho (1 / a) *
        Erdos970.NumberTheoryLean.Dickman.rho (1 / b))) := by
  sorry

/-- 推论 2。严格递增排列的自然密度为二分之一。 -/
theorem increasing_order :
    Tendsto (realDensity (fun n => n.maxPrimeFac < (n + 1).maxPrimeFac))
      atTop (𝓝 (1 / 2)) := by
  sorry

/-- 反向严格排列的自然密度也为二分之一。 -/
theorem decreasing_order :
    Tendsto (realDensity (fun n => (n + 1).maxPrimeFac < n.maxPrimeFac))
      atTop (𝓝 (1 / 2)) := by
  sorry

end JointDickmanPaper

end OAI
