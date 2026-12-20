import Mathlib.CategoryTheory.Adjunction.Mates
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 等价与右伴随函子的交换 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.EquivalenceRightAdjointCommutation

noncomputable section

/-! 等价与一个左伴随函子之间的实际交换同构诱导出其右伴随函子的相应交换同构。 -/
open _root_.CategoryTheory
universe u v w z

def rightAdjointCommutesWithEquivalences
    {C : Type u} {D : Type v} [Category.{w} C] [Category.{z} D]
    {P : C ⥤ D} {R : D ⥤ C} (adj : P ⊣ R)
    (E : C ≌ C) (F : D ≌ D) (e : E.functor ⋙ P ≅ P ⋙ F.functor) :
    R ⋙ E.functor ≅ F.functor ⋙ R := by
  let d : F.inverse ⋙ R ≅ R ⋙ E.inverse :=
    conjugateIsoEquiv (adj.comp F.toAdjunction) (E.toAdjunction.comp adj) e
  exact (CategoryTheory.Functor.leftUnitor (R ⋙ E.functor)).symm ≪≫
    CategoryTheory.Functor.isoWhiskerRight F.unitIso (R ⋙ E.functor) ≪≫
    CategoryTheory.Functor.associator F.functor F.inverse (R ⋙ E.functor) ≪≫
    CategoryTheory.Functor.isoWhiskerLeft F.functor (CategoryTheory.Functor.associator F.inverse R E.functor).symm ≪≫
    CategoryTheory.Functor.isoWhiskerLeft F.functor (CategoryTheory.Functor.isoWhiskerRight d E.functor) ≪≫
    CategoryTheory.Functor.isoWhiskerLeft F.functor (CategoryTheory.Functor.associator R E.inverse E.functor) ≪≫
    CategoryTheory.Functor.isoWhiskerLeft F.functor (CategoryTheory.Functor.isoWhiskerLeft R E.counitIso) ≪≫
    CategoryTheory.Functor.isoWhiskerLeft F.functor (CategoryTheory.Functor.rightUnitor R)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.EquivalenceRightAdjointCommutation
