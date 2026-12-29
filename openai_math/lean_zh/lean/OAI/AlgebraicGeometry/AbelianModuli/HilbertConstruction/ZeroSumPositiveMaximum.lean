import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.SumHighWeightCount
import Mathlib.Data.Finset.Max
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 和为零时最大值为正 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ZeroSumPositiveMaximum

noncomputable section

/-! 非零的有限组实权重若总和为零，则最大值为正。 -/
open scoped BigOperators Classical
universe u

theorem zeroSum_nonzero_exists_positive_maximum {ι : Type u} [Fintype ι]
    (a : ι → ℝ) (ha : ∑ i, a i = 0) (hne : a ≠ 0) :
    ∃ i₀, 0 < a i₀ ∧ ∀ i, a i ≤ a i₀ := by
  obtain ⟨i, _⟩ := Function.ne_iff.mp hne
  obtain ⟨i₀, _, hmax⟩ := Finset.exists_max_image Finset.univ a ⟨i, Finset.mem_univ _⟩
  refine ⟨i₀, ?_, fun i => hmax i (Finset.mem_univ _)⟩
  by_contra hh
  have hnonpos : ∀ i ∈ (Finset.univ : Finset ι), a i ≤ 0 :=
    fun i hi => (hmax i hi).trans (le_of_not_gt hh)
  have hz := (Finset.sum_eq_zero_iff_of_nonpos hnonpos).mp ha
  apply hne
  funext i
  exact hz i (Finset.mem_univ _)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ZeroSumPositiveMaximum
