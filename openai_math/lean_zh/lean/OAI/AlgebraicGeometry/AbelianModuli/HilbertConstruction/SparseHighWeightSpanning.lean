import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.SumHighWeightCount
import Mathlib.LinearAlgebra.Span.Basic
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 稀疏构型中的高权张成性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.SparseHighWeightSpanning

noncomputable section

/-! 超平面稀疏性蕴含高权标号所对应的向量张成全空间。
这是用行列式锥作分离论证时所需的几何条件。 -/
open scoped BigOperators Classical
universe u v
variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
variable {ι : Type v} [Fintype ι]

theorem sparse_highWeight_labels_span (v : ι → V) (r : ℕ) (hr : 1 ≤ r)
    (hs : ∀ W : Submodule K V, W ≠ ⊤ →
      r * (Finset.univ.filter (fun i => v i ∈ W)).card < Fintype.card ι)
    (a : ι → ℝ) (ha : ∑ i, a i = 0) (M : ℝ) (hM : 0 < M) (hmax : ∀ i, a i ≤ M) :
    Submodule.span K (v '' {i | -M < ((r : ℝ) - 1) * a i}) = ⊤ := by
  let H := Finset.univ.filter (fun i => -M < ((r : ℝ) - 1) * a i)
  let W := Submodule.span K (v '' {i | -M < ((r : ℝ) - 1) * a i})
  by_contra hW
  have hsub : H ⊆ Finset.univ.filter (fun i => v i ∈ W) := by
    intro i hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, Submodule.subset_span ?_⟩
    exact ⟨i, (Finset.mem_filter.mp hi).2, rfl⟩
  have hcount := SumHighWeightCount.zeroSum_strictHighWeight_count a ha M hM hmax r hr
  have hlt := hs W hW
  have hle := Nat.mul_le_mul_left r (Finset.card_le_card hsub)
  exact (not_lt_of_ge (hcount.trans hle)) hlt

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.SparseHighWeightSpanning
