import Mathlib.AlgebraicGeometry.ResidueField
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 用仿射点判别 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Open.AffinePointDetection

noncomputable section

/-! 开子集由落在其中的那些从仿射概形出发的态射确定。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

theorem opens_eq_of_affine_range_iff {X : Scheme.{u}} (U V : X.Opens)
    (h : ∀ (R : CommRingCat.{u}) (x : Spec R ⟶ X),
      Set.range x ⊆ (U : Set X) ↔ Set.range x ⊆ (V : Set X)) : U = V := by
  apply TopologicalSpace.Opens.ext
  apply Set.ext
  intro p
  have hp := h (X.residueField p) (X.fromSpecResidueField p)
  rw [Scheme.range_fromSpecResidueField, Set.singleton_subset_iff, Set.singleton_subset_iff] at hp
  exact hp

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Open.AffinePointDetection
