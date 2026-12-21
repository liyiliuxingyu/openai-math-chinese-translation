import Mathlib.AlgebraicGeometry.Scheme
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 像集判据 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Open.RangeCriterion

/-! 一个概形态射落在某开集内，当且仅当该开集的逆像是整个源概形。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

theorem range_subset_open_iff_preimage_eq_top {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) :
    Set.range f ⊆ (U : Set Y) ↔ f ⁻¹ᵁ U = ⊤ := by
  constructor
  · intro h
    apply top_unique
    intro x _
    exact h ⟨x, rfl⟩
  · intro h y hy
    obtain ⟨x, rfl⟩ := hy
    have hx : x ∈ f ⁻¹ᵁ U := h.symm ▸ (show x ∈ (⊤ : X.Opens) from trivial)
    exact hx

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Open.RangeCriterion
