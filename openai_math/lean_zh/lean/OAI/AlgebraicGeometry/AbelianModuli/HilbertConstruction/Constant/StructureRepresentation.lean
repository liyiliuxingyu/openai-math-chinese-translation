import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Structure.PushforwardFunctor
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ConstantScheme.Translations
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 结构层的表示 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Constant.StructureRepresentation

noncomputable section

/-! 常挠子通过正则函数的拉回作用在其结构层的实际正向像上。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
universe u
variable (S : Scheme.{u}) (G : Type u) [Group G]

def constantStructurePushforward : S.Modules :=
  (Structure.PushforwardFunctor.structurePushforwardFunctor S).obj (.op (ConstantScheme.Iff.constantScheme S G))

def constantStructureRepresentation : G →* End (constantStructurePushforward S G) where
  toFun a := (Structure.PushforwardFunctor.structurePushforwardFunctor S).map (ConstantScheme.Translations.constantSchemeRightTranslation S G a).op
  map_one' := by
    change (Structure.PushforwardFunctor.structurePushforwardFunctor S).map (ConstantScheme.Translations.constantSchemeRightTranslation S G 1).op = 𝟙 _
    rw [ConstantScheme.Translations.constantSchemeRightTranslation_one]
    exact (Structure.PushforwardFunctor.structurePushforwardFunctor S).map_id _
  map_mul' a b := by
    change (Structure.PushforwardFunctor.structurePushforwardFunctor S).map (ConstantScheme.Translations.constantSchemeRightTranslation S G (a * b)).op =
      (Structure.PushforwardFunctor.structurePushforwardFunctor S).map (ConstantScheme.Translations.constantSchemeRightTranslation S G b).op ≫
        (Structure.PushforwardFunctor.structurePushforwardFunctor S).map (ConstantScheme.Translations.constantSchemeRightTranslation S G a).op
    rw [← ConstantScheme.Translations.constantSchemeRightTranslation_comp S G a b]
    exact (Structure.PushforwardFunctor.structurePushforwardFunctor S).map_comp _ _

theorem constantStructureRepresentation_app (a : G) (U : S.Opens)
    (s : Γ((ConstantScheme.Iff.constantScheme S G).left, (ConstantScheme.Iff.constantScheme S G).hom ⁻¹ᵁ U)) :
    (constantStructureRepresentation S G a).app U s =
      (ConstantScheme.Translations.constantSchemeRightTranslation S G a).left.appLE
        ((ConstantScheme.Iff.constantScheme S G).hom ⁻¹ᵁ U) ((ConstantScheme.Iff.constantScheme S G).hom ⁻¹ᵁ U)
        (Structure.PushforwardMorphism.overMorphism_preimage_le _ _ _ (ConstantScheme.Translations.constantSchemeRightTranslation S G a).w U) s :=
  Structure.PushforwardMorphism.structurePushforwardOverMorphism_app _ _ _ (ConstantScheme.Translations.constantSchemeRightTranslation S G a).w U s

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Constant.StructureRepresentation
