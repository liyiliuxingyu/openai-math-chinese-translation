import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Geometric.MorphismFunctor
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Geometric.MorphismEquality
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 态射在域上的相等性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Geometric.MorphismFieldEquality

noncomputable section

/-! 在所有域上的拉回均相等这一性质，在对族态射作实际的几何基变换后仍然成立。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
universe u

theorem geometricFamilyMorphismBaseChange_fieldEquality
    {S : Scheme.{u}} {A B U T : Over S} (c : U ⟶ T)
    (f q : (Over.pullback T.hom).obj A ⟶ (Over.pullback T.hom).obj B)
    (h : ∀ (K : Type u) [Field K] (s : Spec (.of K) ⟶ T.left),
      (Over.pullback s).map f = (Over.pullback s).map q) :
    ∀ (K : Type u) [Field K] (s : Spec (.of K) ⟶ U.left),
      (Over.pullback s).map (MorphismBaseChange.geometricFamilyMorphismBaseChange c f) =
        (Over.pullback s).map (MorphismBaseChange.geometricFamilyMorphismBaseChange c q) := by
  intro K _ s
  let V : Over S := Over.mk (s ≫ U.hom)
  let d : V ⟶ U := Over.homMk s rfl
  apply (MorphismEquality.geometricFamilyMorphismBaseChange_eq_iff d _ _).mp
  rw [MorphismFunctor.geometricFamilyMorphismBaseChange_composition, MorphismFunctor.geometricFamilyMorphismBaseChange_composition]
  exact (MorphismEquality.geometricFamilyMorphismBaseChange_eq_iff (d ≫ c) f q).mpr (h K (s ≫ c.left))

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Geometric.MorphismFieldEquality
