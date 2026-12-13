module
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
public import Mathlib

public section

namespace OAI.NumberTheory.Transcendence.Schanuel

open KaehlerDifferential

/-- `z` 的微分减去
`Complex.exp z` 的对数微分所得的差。 -/
@[expose] noncomputable def discrepancy (z : ℂ) : Ω[ℂ⁄ℚ] :=
  D ℚ ℂ z - (Complex.exp z)⁻¹ • D ℚ ℂ (Complex.exp z)

/-- 有限元组各分量的偏差张成一个复向量空间，
其维数等于该元组的有理秩。 -/
theorem finrank_span_discrepancy (ι : Type) [Finite ι] (z : ι → ℂ) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range (discrepancy ∘ z))) =
      Module.finrank ℚ (Submodule.span ℚ (Set.range z)) := by
  sorry

/-- 存在同一个复数域上的有理线性导子，使它关于指数链式法则的偏差
在所有复数处都等于给定的加性映射的值。 -/
theorem exists_derivation_discrepancy_eq (f : ℂ →+ ℂ) :
    ∃ δ : Derivation ℚ ℂ ℂ, ∀ z : ℂ, δ z - δ (Complex.exp z) / Complex.exp z = f z := by
  sorry

end OAI.NumberTheory.Transcendence.Schanuel
