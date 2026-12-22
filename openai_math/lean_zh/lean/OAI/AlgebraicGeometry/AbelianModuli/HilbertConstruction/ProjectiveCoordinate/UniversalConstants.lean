import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Coordinate.LocalRingPullbackConstants
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Universal.GlobalFunctionsLocalCriterion
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 普遍常数 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ProjectiveCoordinate.UniversalConstants

noncomputable section

/-! 诺特环上带标点的固有光滑且几何连通的射影坐标族经任意概形基变换后，都只有来自基底的整体函数。 -/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry

universe u

theorem projectiveCoordinate_baseChange_globalFunctions_isIso
    {R : Type u} [CommRing R] [IsNoetherianRing R] {n : ℕ}
    (I : HomogeneousIdeal (HilbertScheme.Presentations.Hilbert.Polynomial.GradedHilbert.grading R n))
    [IsProper (HilbertScheme.Presentations.Projective.Flatness.GradedHilbert.projectiveStructureMap (HilbertScheme.Presentations.Graded.Quotient.GradedHilbert.quotientGrading I))]
    [Smooth (HilbertScheme.Presentations.Projective.Flatness.GradedHilbert.projectiveStructureMap (HilbertScheme.Presentations.Graded.Quotient.GradedHilbert.quotientGrading I))]
    [GeometricallyConnected (HilbertScheme.Presentations.Projective.Flatness.GradedHilbert.projectiveStructureMap (HilbertScheme.Presentations.Graded.Quotient.GradedHilbert.quotientGrading I))]
    (x : Spec (.of R) ⟶ Proj (HilbertScheme.Presentations.Graded.Quotient.GradedHilbert.quotientGrading I))
    (hx : x ≫ HilbertScheme.Presentations.Projective.Flatness.GradedHilbert.projectiveStructureMap (HilbertScheme.Presentations.Graded.Quotient.GradedHilbert.quotientGrading I) = 𝟙 _)
    {T Y : Scheme.{u}} {a : Y ⟶ Proj (HilbertScheme.Presentations.Graded.Quotient.GradedHilbert.quotientGrading I)} {b : Y ⟶ T} {c : T ⟶ Spec (.of R)}
    (H : IsPullback a b (HilbertScheme.Presentations.Projective.Flatness.GradedHilbert.projectiveStructureMap (HilbertScheme.Presentations.Graded.Quotient.GradedHilbert.quotientGrading I)) c) : IsIso b.appTop :=
  Universal.GlobalFunctionsLocalCriterion.universal_globalFunctions_isIso_of_localRingConstants
    (HilbertScheme.Presentations.Projective.Flatness.GradedHilbert.projectiveStructureMap (HilbertScheme.Presentations.Graded.Quotient.GradedHilbert.quotientGrading I)) x hx
    (fun _ _ _ d => Coordinate.LocalRingPullbackConstants.projectiveCoordinate_localRingPullback_globalFunctions_isIso I x hx d) H

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ProjectiveCoordinate.UniversalConstants
