import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Geometric.MorphismBaseChange
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 态射与同构 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Geometric.MorphismIsomorphisms

noncomputable section

/-! 对族作几何基变换所得的态射是同构，当且仅当范畴论意义下的拉回态射是同构。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

theorem geometricFamilyMorphismBaseChange_isIso_iff {S : Scheme.{u}} {U T A B : Over S}
    (c : U ⟶ T) (f : (Over.pullback T.hom).obj A ⟶ (Over.pullback T.hom).obj B) :
    IsIso (MorphismBaseChange.geometricFamilyMorphismBaseChange c f) ↔ IsIso ((Over.pullback c.left).map f) := by
  simp only [MorphismBaseChange.geometricFamilyMorphismBaseChange, isIso_comp_left_iff, isIso_comp_right_iff]

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Geometric.MorphismIsomorphisms
