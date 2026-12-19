import Mathlib.AlgebraicGeometry.Morphisms.Separated
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 开子概形与支配性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.DominantOpen.DominantOpenLift

noncomputable section

/-! 若支配态射经由一个开子概形分解，则到该开子概形的态射仍是支配态射。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

theorem dominant_lift {X Y Z : Scheme.{u}} (i : X ⟶ Z) [IsOpenImmersion i]
    (g : Y ⟶ Z) [IsDominant g] (h : Set.range g ⊆ Set.range i) :
    IsDominant (IsOpenImmersion.lift i g h) := by
  constructor
  apply i.isOpenEmbedding.isEmbedding.isInducing.dense_iff.mpr
  intro x
  rw [← Set.range_comp]
  have he : i ∘ IsOpenImmersion.lift i g h = g :=
    funext (fun y => congrArg (fun a : Y ⟶ Z => a y) (IsOpenImmersion.lift_fac i g h))
  rw [he]
  exact g.denseRange (i x)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.DominantOpen.DominantOpenLift
