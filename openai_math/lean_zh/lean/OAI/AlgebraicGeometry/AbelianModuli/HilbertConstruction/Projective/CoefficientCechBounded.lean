import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.CoefficientCechFunctor
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 系数 Čech 复形的有界性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.CoefficientCechBounded

noncomputable section

/-! 射影系数 Čech 复形在超过覆盖所给出的界的次数上消失。 -/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry

universe u

variable {R : Type u} [CommRing R] {n : ℕ} (I : HomogeneousIdeal (HilbertScheme.Presentations.Hilbert.Polynomial.GradedHilbert.grading R n))

theorem projectiveCoefficientCech_bounded (M : (Proj (HilbertScheme.Presentations.Graded.Quotient.GradedHilbert.quotientGrading I)).Modules)
    (q : ℕ) (hq : n + 1 ≤ q) : IsZero (((CoefficientCechFunctor.projectiveCoefficientCechFunctor I).obj M).X q) :=
  Ordered.CoefficientCechComplex.orderedCoefficientCechObject_isZero_of_card_le _ M (CechCover.projectiveCechOpens I) q
    (by simpa only [Fintype.card_ulift, Fintype.card_fin] using hq)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.CoefficientCechBounded
