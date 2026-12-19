import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Additive.SheafInverseImageComposition
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 逆像的相容性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Constant.InverseImageCoherence

noncomputable section

/-! 常层的比较与实际逆像函子的恒等和复合相容。通过伴随性，可由最大开集上截面的正向像之间的严格比较推出这种相容性。 -/
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.Functor _root_.TopologicalSpace
universe u

variable {X Y Z : TopCat.{u}}

theorem constantSheafInverseImage_id (X : TopCat.{u}) :
    SheafInverseImage.constantSheafInverseImageIso (𝟙 X) =
      isoWhiskerLeft (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
        (Additive.SheafInverseImageComposition.additiveSheafInverseImageIdIso X) ≪≫
      rightUnitor (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) := by
  apply Adjunction.leftAdjointCompIso_comp_id
  ext F x
  rfl

theorem constantSheafInverseImage_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    isoWhiskerLeft (constantSheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{u})
        (Additive.SheafInverseImageComposition.additiveSheafInverseImageCompIso f g) ≪≫ SheafInverseImage.constantSheafInverseImageIso (f ≫ g) =
      (associator (constantSheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{u})
        (TopCat.Sheaf.pullback AddCommGrpCat.{u} g)
        (TopCat.Sheaf.pullback AddCommGrpCat.{u} f)).symm ≪≫
      isoWhiskerRight (SheafInverseImage.constantSheafInverseImageIso g)
        (TopCat.Sheaf.pullback AddCommGrpCat.{u} f) ≪≫ SheafInverseImage.constantSheafInverseImageIso f := by
  apply Adjunction.leftAdjointCompIso_assoc
    (constantSheafAdj (Opens.grothendieckTopology Z) AddCommGrpCat.{u} isTerminalTop)
    (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} g)
    (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f)
    (constantSheafAdj (Opens.grothendieckTopology Y) AddCommGrpCat.{u} isTerminalTop)
    (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} (f ≫ g))
    (constantSheafAdj (Opens.grothendieckTopology X) AddCommGrpCat.{u} isTerminalTop)
    (SheafInverseImage.additivePushforwardTopIso g) (Additive.SheafInverseImageComposition.additiveSheafPushforwardCompIso f g)
    (SheafInverseImage.additivePushforwardTopIso (f ≫ g)) (SheafInverseImage.additivePushforwardTopIso f)
  ext F x
  rfl

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Constant.InverseImageCoherence
