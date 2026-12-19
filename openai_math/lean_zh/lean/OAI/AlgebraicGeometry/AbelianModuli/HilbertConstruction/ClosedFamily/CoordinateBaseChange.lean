import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ClosedFamily.HomogeneousCoordinates
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.SaturationBaseChange
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.CoefficientFunctoriality
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 坐标的基变换 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 实际系数拉回的典范齐次坐标是扩张后坐标理想的饱和化。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {R A : CommRingCat.{u}} {n : ℕ}
variable (F : Closed.Families.FlatClosedFamily (Projective.ProjectivePresentations.affineProjectiveSpace R n)) (φ : R ⟶ A)

theorem Closed.Families.FlatClosedFamily.homogeneousIdeal_coefficientBaseChange :
    letI : Algebra R A := φ.hom.toAlgebra
    (F.pullbackAlong (Projective.CoefficientFunctoriality.polynomialProjectiveMap φ n) (Spec.map φ)
      (Projective.CoefficientFunctoriality.polynomialProjectiveMap_isPullback φ n)).homogeneousIdeal =
        HilbertScheme.Presentations.Projective.Saturation.GradedHilbert.projectiveSaturation (HilbertScheme.Presentations.Graded.BaseChange.GradedHilbert.extendedHomogeneousIdeal (S := A) F.homogeneousIdeal) := by
  let : Algebra R A := φ.hom.toAlgebra
  have hF : (HilbertScheme.Presentations.Projective.Quotient.GradedHilbert.projectiveQuotientInclusion F.homogeneousIdeal).ker = F.ideal :=
    HilbertScheme.Presentations.Projective.IdealEquivalence.GradedHilbert.projectiveQuotient_homogeneousIdealOfSheaf F.ideal
  have he : (HilbertScheme.Presentations.Projective.Quotient.GradedHilbert.projectiveQuotientInclusion (HilbertScheme.Presentations.Graded.BaseChange.GradedHilbert.extendedHomogeneousIdeal (S := A) F.homogeneousIdeal)).ker =
      F.ideal.comap (Projective.CoefficientFunctoriality.polynomialProjectiveMap φ n) :=
    (Projective.IdealBaseChange.projectiveQuotientIdeal_baseChange F.homogeneousIdeal).trans
      (congrArg (fun I => I.comap (Projective.CoefficientFunctoriality.polynomialProjectiveMap φ n)) hF)
  exact congrArg HilbertScheme.Presentations.ChartHomogeneousIdeal.GradedHilbert.homogeneousIdealOfSheaf he.symm

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
