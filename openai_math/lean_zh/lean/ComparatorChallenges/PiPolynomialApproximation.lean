module
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
public import Mathlib

public section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation

open Filter Polynomial Real

/-- 当 P 遍历次数至多为 d、系数范数至多为 H 的非零整系数多项式时，
|P(π)| 的最小值为 H^(-d + o(1))。 -/
theorem polynomial_approximation (d : ℕ) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ H : ℝ in atTop,
      (∀ P : ℤ[X], P ≠ 0 → P.natDegree ≤ d → P.supNorm ≤ H →
        H ^ (-(d : ℝ) - ε) ≤ |aeval π P|) ∧
      ∃ P : ℤ[X], P ≠ 0 ∧ P.natDegree ≤ d ∧ P.supNorm ≤ H ∧
        |aeval π P| ≤ H ^ (-(d : ℝ) + ε) := by
  sorry

/-- 以不超过 H 的公分母对 π, …, π^d 作最佳同时逼近，
将误差乘以该公分母后，所得值为 H^(-1/d + o(1))。 -/
theorem simultaneous_approximation (d : ℕ) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ H : ℝ in atTop,
      (∀ q : ℤ, 1 ≤ q → (q : ℝ) ≤ H → ∀ p : Fin d → ℤ,
        H ^ (-(1 / (d : ℝ)) - ε) ≤ ‖fun i : Fin d => (q : ℝ) * π ^ (i.val + 1) - p i‖) ∧
      ∃ (q : ℤ) (p : Fin d → ℤ), 1 ≤ q ∧ (q : ℝ) ≤ H ∧
        ‖fun i : Fin d => (q : ℝ) * π ^ (i.val + 1) - p i‖ ≤ H ^ (-(1 / (d : ℝ)) + ε) := by
  sorry

end OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation
