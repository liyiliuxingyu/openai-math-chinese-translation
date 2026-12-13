module
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
public import Mathlib
public import OAI.NumberTheory.Transcendence.Proofs.EulerPi

/-! # 指数函数值与 π 的代数无关性 -/

public section

local notation "ℚ̄" => algebraicClosure ℚ ℂ

namespace OAI.NumberTheory.Transcendence.Exponential

theorem algebraicIndependent_exp_pi (β : ℂ) (hβ : β ∈ ℚ̄) (hne : β ≠ 0) :
    AlgebraicIndependent ℚ̄ (![Complex.exp β, (Real.pi : ℂ)] : Fin 2 → ℂ) :=
  ExpAndPi.assembled β hβ hne

theorem algebraicIndependent_e_pi :
    AlgebraicIndependent ℚ ![Real.exp 1, Real.pi] := by
  apply AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom ℚ ℝ ℂ)
  have h : AlgebraicIndependent ℚ̄ ![(Real.exp 1 : ℂ), (Real.pi : ℂ)] := EAndPi.assembled
  convert h.restrictScalars (algebraMap ℚ ℚ̄).injective using 1
  ext i
  fin_cases i <;> rfl

theorem algebraicIndependent_e_add_pi_e_mul_pi :
    AlgebraicIndependent ℚ̄ ![↑(Real.exp 1 + Real.pi), (↑(Real.exp 1 * Real.pi) : ℂ)] :=
  SumAndProduct.assembled

end OAI.NumberTheory.Transcendence.Exponential
