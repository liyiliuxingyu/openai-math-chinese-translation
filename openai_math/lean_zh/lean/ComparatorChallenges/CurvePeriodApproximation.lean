module
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
public import Mathlib

/-! # 实值曲线周期的精确逼近 -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open KaehlerDifferential

local notation "ℚ̄" => algebraicClosure ℚ ℂ

/-- 沿路径的迭代积分，其中每个一次微分形式都是形如 f dg 的项的有限和。 -/
def iteratedIntegral {A : Type} (c : ℝ → A → ℂ) : List (List (A × A)) → ℝ → ℂ
  | [], _ => 1
  | ω :: l, t => ∫ s in (0 : ℝ)..t,
      (ω.map fun p => c s p.1 * deriv (fun u => c u p.2) s).sum * iteratedIntegral c l s

/-- 在代数数域上的光滑仿射曲线上，沿端点为代数点的分段 C¹ 路径
取迭代积分，由这些积分在代数数域上生成的域。 -/
def curvePeriodField : IntermediateField ℚ̄ ℂ :=
  IntermediateField.adjoin ℚ̄ {z | ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℚ̄ A)
    (_ : Algebra.Smooth ℚ̄ A) (c : ℝ → A →ₐ[ℚ̄] ℂ),
    Module.rankAtStalk (R := A) Ω[A⁄ℚ̄] = 1 ∧
    (∀ f, ContinuousOn (fun s => c s f) (Set.Icc 0 1)) ∧
    (∃ (n : ℕ) (t : ℕ → ℝ), t 0 = 0 ∧ t n = 1 ∧
      ∀ i, i < n → t i < t (i + 1) ∧
        ∀ f, ContDiffOn ℝ 1 (fun s => c s f) (Set.Icc (t i) (t (i + 1)))) ∧
    (∀ f, c 0 f ∈ ℚ̄) ∧ (∀ f, c 1 f ∈ ℚ̄) ∧
    ∃ l, z = iteratedIntegral (fun s => c s) l 1}

open Filter Polynomial

/-- 曲线周期域中的每个无理实数的无理性指数均为 2。 -/
theorem irrationality_exponent (ξ : ℝ) (hξ : (ξ : ℂ) ∈ curvePeriodField) (hi : Irrational ξ) :
    (⨆ w : ℝ, ⨆ (_ : ∃ᶠ n : ℕ in atTop, ∃ m : ℤ,
      ξ ≠ m / n ∧ |ξ - m / n| < n ^ (-w)), (w : EReal)) = 2 := by
  sorry

/-- 当 P 遍历次数至多为 d、系数范数至多为 H 的非零整系数多项式时，
|P(ξ)| 的最小值为 H^(-d + o(1))。 -/
theorem polynomial_approximation (ξ : ℝ) (hξ : (ξ : ℂ) ∈ curvePeriodField)
    (ht : Transcendental ℚ ξ) (d : ℕ) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ H : ℝ in atTop,
      (∀ P : ℤ[X], P ≠ 0 → P.natDegree ≤ d → P.supNorm ≤ H →
        H ^ (-(d : ℝ) - ε) ≤ |aeval ξ P|) ∧
      ∃ P : ℤ[X], P ≠ 0 ∧ P.natDegree ≤ d ∧ P.supNorm ≤ H ∧
        |aeval ξ P| ≤ H ^ (-(d : ℝ) + ε) := by
  sorry

/-- 以不超过 H 的公分母对 ξ, …, ξ^d 作最佳同时逼近，
将误差乘以该公分母后，所得值为 H^(-1/d + o(1))。 -/
theorem simultaneous_approximation (ξ : ℝ) (hξ : (ξ : ℂ) ∈ curvePeriodField)
    (ht : Transcendental ℚ ξ) (d : ℕ) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ H : ℝ in atTop,
      (∀ q : ℤ, 1 ≤ q → (q : ℝ) ≤ H → ∀ p : Fin d → ℤ,
        H ^ (-(1 / (d : ℝ)) - ε) ≤ ‖fun i : Fin d => (q : ℝ) * ξ ^ (i.val + 1) - p i‖) ∧
      ∃ (q : ℤ) (p : Fin d → ℤ), 1 ≤ q ∧ (q : ℝ) ≤ H ∧
        ‖fun i : Fin d => (q : ℝ) * ξ ^ (i.val + 1) - p i‖ ≤ H ^ (-(1 / (d : ℝ)) + ε) := by
  sorry

end OAI.NumberTheory.Transcendence.CurvePeriods
