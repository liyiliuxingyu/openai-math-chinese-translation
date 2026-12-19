import Mathlib.AlgebraicGeometry.AlgClosed.Basic
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 闭有理点 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ClosedRationalPoints

noncomputable section

/-! 代数闭域上局部有限型的非空概形有有理点。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

theorem nonempty_locallyFiniteType_exists_section {K : Type u} [Field K] [IsAlgClosed K]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of K)) [LocallyOfFiniteType p] [Nonempty X] :
    ∃ s : Spec (.of K) ⟶ X, s ≫ p = 𝟙 _ := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace p
  obtain ⟨x, _, hx⟩ := nonempty_inter_closedPoints
    (show (Set.univ : Set X).Nonempty from ⟨Nonempty.some inferInstance, trivial⟩)
    isOpen_univ.isLocallyClosed
  exact ⟨pointOfClosedPoint p x hx, pointOfClosedPoint_comp p x hx⟩

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ClosedRationalPoints
