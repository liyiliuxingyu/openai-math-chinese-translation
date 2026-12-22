import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.PositiveTwist.CechDifferentialValues
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.GradedCechDifferential
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.ModuleCechTermExt
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # Čech 微分的相容性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.PositiveTwist.CechDifferentialCompatibility

noncomputable section

/-! 非负扭转的实际 Čech 复形逐项等价与完整的微分可交换。 -/

open _root_.AlgebraicGeometry

universe u

variable {R : Type u} [CommRing R] {n : ℕ} (I : HomogeneousIdeal (HilbertScheme.Presentations.Hilbert.Polynomial.GradedHilbert.grading R n))

theorem positiveTwistCechTermEquiv_differential (d q : ℕ)
    (x : (((Projective.CoefficientCechFunctor.projectiveCoefficientCechFunctor I).obj (ProjectiveTwisting.Bundle.projectiveTwistingBundle I d).sheaf).X q)) :
    CechTermEquivalence.positiveTwistCechTermEquiv I d (q + 1)
      (Ordered.CoefficientCechComplex.orderedCoefficientCechDifferential (Coefficient.ModulePresheaf.schemeCoefficientMap (HilbertScheme.Presentations.Projective.Flatness.GradedHilbert.projectiveStructureMap (HilbertScheme.Presentations.Graded.Quotient.GradedHilbert.quotientGrading I)))
        (ProjectiveTwisting.Bundle.projectiveTwistingBundle I d).sheaf (Projective.CechCover.projectiveCechOpens I) q x) =
      HilbertScheme.Presentations.ModuleCech.Terms.ProjectiveCech.moduleCechTermDifferential (σ := Fin (n + 1)) R (HilbertScheme.Presentations.Hilbert.Polynomial.GradedHilbert.CoordinateRing R n ⧸ I.toIdeal)
        (HilbertScheme.Presentations.Coordinate.IntegerQuotient.GradedHilbert.integerQuotientGrading I) (d : ℤ) (q + 1) (CechTermEquivalence.positiveTwistCechTermEquiv I d q x) := by
  apply Projective.ModuleCechTermExt.projectiveModuleCechTerm_ext I (d : ℤ) (q + 1)
  intro a
  exact (CechDifferentialValues.positiveTwistCechTermEquiv_differential_value I d q x a).trans
    (Projective.GradedCechDifferential.projectiveModuleCechDifferential_ordered I a (CechTermEquivalence.positiveTwistCechTermEquiv I d q x).val).symm

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.PositiveTwist.CechDifferentialCompatibility
