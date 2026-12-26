import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.NegativeTwist.CechHomologyFiniteness
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.CechCoproductFiniteness
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.NegativeTwistCover
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 负扭转覆盖的上同调 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective

noncomputable section

/-! 所构造的有限负扭转覆盖的 Čech 上同调在每个次数上都是有限生成的。 -/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry

universe u

variable {R : Type u} [CommRing R] [IsNoetherianRing R] {n : ℕ}
    {I : HomogeneousIdeal (HilbertScheme.Presentations.Hilbert.Polynomial.GradedHilbert.grading R n)} {M : (Proj (HilbertScheme.Presentations.Graded.Quotient.GradedHilbert.quotientGrading I)).Modules}

theorem NegativeTwistCover.ProjectiveNegativeTwistCover.source_cech_homology_finite (D : NegativeTwistCover.ProjectiveNegativeTwistCover I M) (q : ℕ) :
    Module.Finite R (((CoefficientCechFunctor.projectiveCoefficientCechFunctor I).obj D.source).homology q) := by
  let : Finite D.index := D.finite
  exact CechCoproductFiniteness.projectiveCech_homology_finite_coproduct I _ q
    (fun i ↦ NegativeTwist.CechHomologyFiniteness.negativeTwistCech_homology_finite I (D.degree i) q)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective
