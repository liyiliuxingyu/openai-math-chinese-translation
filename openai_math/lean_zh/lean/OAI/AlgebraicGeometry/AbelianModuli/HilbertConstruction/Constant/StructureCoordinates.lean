import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Constant.StructureRepresentation
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Constant.OpenFunctionTranslationValues
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 结构层的坐标 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Constant.StructureCoordinates

noncomputable section

/-! 常挠子的实际层作用在底的每个开集上的截面上化为正则表示。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
universe u
variable (S : Scheme.{u}) (G : Type u) [Group G]

theorem constantStructureRepresentation_coordinates (a : G) (U : S.Opens)
    (s : Γ((ConstantScheme.Iff.constantScheme S G).left, (ConstantScheme.Iff.constantScheme S G).hom ⁻¹ᵁ U)) (i : G) :
    (ConstantScheme.OpenFunctions.constantSchemeOpenRingIso S G U).hom ((StructureRepresentation.constantStructureRepresentation S G a).app U s) i =
      (ConstantScheme.OpenFunctions.constantSchemeOpenRingIso S G U).hom s (i * a) :=
  (congrArg (fun z => (ConstantScheme.OpenFunctions.constantSchemeOpenRingIso S G U).hom z i)
    (StructureRepresentation.constantStructureRepresentation_app S G a U s)).trans
      (OpenFunctionTranslationValues.constantSchemeOpenRingIso_translate S G U a s i)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Constant.StructureCoordinates
