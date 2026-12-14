import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Constant.SheafInverseImage
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 层的逆像与复合 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Additive.SheafInverseImageComposition

noncomputable section

/-! 利用涉及直像函子的具体伴随关系，构造阿贝尔群层的逆像函子关于恒等映射和复合映射的同构。 -/
open _root_.CategoryTheory _root_.CategoryTheory.Limits
universe u

variable {X Y Z : TopCat.{u}}

def additiveSheafPushforwardIdIso (X : TopCat.{u}) :
    TopCat.Sheaf.pushforward AddCommGrpCat.{u} (𝟙 X) ≅ 𝟭 (X.Sheaf AddCommGrpCat.{u}) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl)

def additiveSheafPushforwardCompIso (f : X ⟶ Y) (g : Y ⟶ Z) :
    TopCat.Sheaf.pushforward AddCommGrpCat.{u} f ⋙
      TopCat.Sheaf.pushforward AddCommGrpCat.{u} g ≅
    TopCat.Sheaf.pushforward AddCommGrpCat.{u} (f ≫ g) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl)

def additiveSheafInverseImageIdIso (X : TopCat.{u}) :
    TopCat.Sheaf.pullback AddCommGrpCat.{u} (𝟙 X) ≅ 𝟭 (X.Sheaf AddCommGrpCat.{u}) :=
  Adjunction.leftAdjointIdIso
    (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} (𝟙 X))
    (additiveSheafPushforwardIdIso X)

def additiveSheafInverseImageCompIso (f : X ⟶ Y) (g : Y ⟶ Z) :
    TopCat.Sheaf.pullback AddCommGrpCat.{u} g ⋙
      TopCat.Sheaf.pullback AddCommGrpCat.{u} f ≅
    TopCat.Sheaf.pullback AddCommGrpCat.{u} (f ≫ g) :=
  Adjunction.leftAdjointCompIso
    (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} g)
    (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f)
    (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} (f ≫ g))
    (additiveSheafPushforwardCompIso f g)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Additive.SheafInverseImageComposition
