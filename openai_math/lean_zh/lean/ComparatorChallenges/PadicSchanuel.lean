module
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
public import Mathlib

/-! # p 进 Schanuel 定理 -/

@[expose] public section

/-- p 进指数函数的收敛半径。 -/
noncomputable def PadicComplex.expRadius (p : ℕ) : ℝ :=
  (p : ℝ) ^ (-1 / ((p : ℝ) - 1))

namespace OAI.NumberTheory.Transcendence.PadicSchanuel

open PadicComplex NormedSpace KaehlerDifferential

/-- 有限元组的有理秩。 -/
noncomputable def rationalRank {ι K : Type*} [Field K] [CharZero K] (z : ι → K) : ℕ :=
  Module.finrank ℚ (Submodule.span ℚ (Set.range z))

/-- `ω(z)`，即泛导子关于指数链式法则的偏差。 -/
noncomputable def discrepancy {K : Type*} [NontriviallyNormedField K] [CharZero K]
    (z : K) : Ω[K⁄ℚ] :=
  (exp z)⁻¹ • D ℚ K (exp z) - D ℚ K z

variable (p : ℕ) [Fact p.Prime] (n : ℕ) (z : Fin n → ℂ_[p])

/-- p 进指数函数的收敛圆盘上的超越次数下界。 -/
theorem trdeg_ge_rationalRank (hz : ∀ i, ‖z i‖ < expRadius p) :
    (rationalRank z : Cardinal) ≤ Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (exp ∘ z))) := by
  sorry

/-- 各偏差张成的空间的维数等于该元组的有理秩。 -/
theorem finrank_span_discrepancy (hz : ∀ i, ‖z i‖ < expRadius p) :
    Module.finrank ℂ_[p] (Submodule.span ℂ_[p] (Set.range (discrepancy ∘ z))) = rationalRank z := by
  sorry

end OAI.NumberTheory.Transcendence.PadicSchanuel
