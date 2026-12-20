import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Geometric.MorphismBaseChange
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 态射的相等性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Geometric.MorphismEquality

noncomputable section

/-! 对族作几何基变换后相等，当且仅当作范畴论意义下的拉回后相等。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

theorem geometricFamilyMorphismBaseChange_eq_iff {S : Scheme.{u}} {U T A B : Over S}
    (c : U ⟶ T) (f q : (Over.pullback T.hom).obj A ⟶ (Over.pullback T.hom).obj B) :
    MorphismBaseChange.geometricFamilyMorphismBaseChange c f = MorphismBaseChange.geometricFamilyMorphismBaseChange c q ↔
      (Over.pullback c.left).map f = (Over.pullback c.left).map q := by
  simp only [MorphismBaseChange.geometricFamilyMorphismBaseChange, cancel_epi, cancel_mono]

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Geometric.MorphismEquality
