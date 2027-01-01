import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.DualAffine.SectionCoefficients
import OAI.RepresentationTheory.Theta.Geometric.Complex.PointsDetectSections
import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Dual.ConstantPointNaturality
import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Complex.TopSectionValues
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 系数的自然性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.DualAffine.CoefficientNaturality

noncomputable section

/-! 实际的对偶数系数与仿射概形之间的拉回交换。
在约化后的有限型源概形上考察两个正则系数，
即可检测相等性。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry
open _root_.CategoryTheory.MonoidalCategory

theorem dualRegularCoefficient_ext (X : Over Foundations.Scheme.ProjectiveSpace.complexBase) [IsAffine X.left]
    [LocallyOfFiniteType X.hom] [IsReduced X.left] (a b : DualNumber Γ(X.left, ⊤))
    (h : ∀ p : ComplexPoints.Analytic.SchemePointHomeomorphs.schemeComplexPoints X,
      Dual.NumberCoefficients.dualNumberAlgMap (Foundations.Scheme.AffineSchemeComplexPoints.affineNativePointEquiv X p) a =
        Dual.NumberCoefficients.dualNumberAlgMap (Foundations.Scheme.AffineSchemeComplexPoints.affineNativePointEquiv X p) b) : a = b := by
  apply TrivSqZeroExt.ext
  · apply RepresentationTheory.Theta.Geometric.Complex.PointsDetectSections.complexSectionValue_top_ext X
    intro p
    have hp := congrArg TrivSqZeroExt.fst (h p)
    change Foundations.Scheme.AffineSchemeComplexPoints.affineNativePointEquiv X p a.fst = Foundations.Scheme.AffineSchemeComplexPoints.affineNativePointEquiv X p b.fst at hp
    simpa only [Complex.TopSectionValues.complexSectionValue_top_formula, Foundations.Scheme.AffineSchemeComplexPoints.affineNativePointEquiv_eval] using hp
  · apply RepresentationTheory.Theta.Geometric.Complex.PointsDetectSections.complexSectionValue_top_ext X
    intro p
    have hp := congrArg TrivSqZeroExt.snd (h p)
    change Foundations.Scheme.AffineSchemeComplexPoints.affineNativePointEquiv X p a.snd = Foundations.Scheme.AffineSchemeComplexPoints.affineNativePointEquiv X p b.snd at hp
    simpa only [Complex.TopSectionValues.complexSectionValue_top_formula, Foundations.Scheme.AffineSchemeComplexPoints.affineNativePointEquiv_eval] using hp

theorem dualAffineSectionCoefficients_natural {X Y : Over Foundations.Scheme.ProjectiveSpace.complexBase}
    [IsAffine X.left] [IsAffine Y.left] [LocallyOfFiniteType X.hom] [IsReduced X.left]
    (f : X ⟶ Y) (s : Γ((LieRanks.dualNumberTest ℂ ⊗ Y).left, ⊤)) :
    SectionCoefficients.dualAffineSectionCoefficients X ((𝟙 (LieRanks.dualNumberTest ℂ) ⊗ₘ f).left.appTop s) =
      Dual.NumberCoefficients.dualNumberAlgMap (Foundations.Scheme.AffineSchemeComplexPoints.affineAppTopAlgHom f) (SectionCoefficients.dualAffineSectionCoefficients Y s) := by
  apply dualRegularCoefficient_ext X
  intro p
  rw [← SectionCoefficients.dualAffineSectionCoefficients_evaluation, Dual.ConstantPointNaturality.dualConstantPoint_sectionValue_natural,
    SectionCoefficients.dualAffineSectionCoefficients_evaluation, Foundations.Scheme.AffineSchemeComplexPoints.affineNativePointEquiv_natural]
  rfl

end

end OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.DualAffine.CoefficientNaturality
