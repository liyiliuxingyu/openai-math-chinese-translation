import Mathlib.AlgebraicGeometry.Morphisms.Affine
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 域值点的仿射性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Field.PointAffine

noncomputable section

/-! 任意概形的每个域值点都是仿射态射。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

theorem fieldPoint_isAffineHom {K : Type u} [Field K] {X : Scheme.{u}}
    (a : Spec (.of K) ⟶ X) : IsAffineHom a := by
  constructor
  intro U _
  by_cases h : Nonempty (a ⁻¹ᵁ U)
  · obtain ⟨x⟩ := h
    have he : a ⁻¹ᵁ U = ⊤ := by
      apply top_unique
      intro y _
      exact (Subsingleton.elim x.val y) ▸ x.property
    exact (congrArg IsAffineOpen he).mpr (isAffineOpen_top (Spec (.of K)))
  · have he : a ⁻¹ᵁ U = ⊥ := by
      apply le_antisymm
      · intro x hx
        exact (h ⟨⟨x, hx⟩⟩).elim
      · exact bot_le
    exact (congrArg IsAffineOpen he).mpr (isAffineOpen_bot (Spec (.of K)))

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Field.PointAffine
