module
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
public import Mathlib
import OAI.NumberTheory.Transcendence.CurvePeriods.PolynomialApproximation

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
  have he (P : ℤ[X]) : ‖aeval (π : ℂ) P‖ = |aeval π P| := by
    have h : aeval (π : ℂ) P = (aeval π P : ℝ) :=
      aeval_algHom_apply (IsScalarTower.toAlgHom ℤ ℝ ℂ) π P
    rw [h, Complex.norm_real, Real.norm_eq_abs]
  have h := (Approx.pi_polynomial_approximation.poly d hd).minResult
  filter_upwards [h.asymptotic ε hε] with H hH
  obtain ⟨lo, P, ⟨hp, hdeg⟩, hn, hi⟩ := hH
  constructor
  · intro Q hQ hQd hQn
    rw [← he]
    exact lo Q ⟨hQ, hQd⟩ hQn
  · exact ⟨P, hp, hdeg, hn, (he P).symm.le.trans hi⟩

/-- 以不超过 H 的公分母对 π, …, π^d 作最佳同时逼近，
将误差乘以该公分母后，所得值为 H^(-1/d + o(1))。 -/
theorem simultaneous_approximation (d : ℕ) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ H : ℝ in atTop,
      (∀ q : ℤ, 1 ≤ q → (q : ℝ) ≤ H → ∀ p : Fin d → ℤ,
        H ^ (-(1 / (d : ℝ)) - ε) ≤ ‖fun i : Fin d => (q : ℝ) * π ^ (i.val + 1) - p i‖) ∧
      ∃ (q : ℤ) (p : Fin d → ℤ), 1 ≤ q ∧ (q : ℝ) ≤ H ∧
        ‖fun i : Fin d => (q : ℝ) * π ^ (i.val + 1) - p i‖ ≤ H ^ (-(1 / (d : ℝ)) + ε) := by
  have h := Approx.pi_polynomial_approximation.simultaneous d hd
  filter_upwards [h.minResult.asymptotic ε hε] with H hH
  obtain ⟨lo, q, hq, hqH, hi⟩ := hH
  constructor
  · intro r hr hrH p
    exact (lo r hr hrH).trans ((h.least r).2 (Set.mem_range_self p))
  · obtain ⟨p, hp⟩ := (h.least q).1
    exact ⟨q, p, hq, hqH, hp.le.trans hi⟩

end OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation
