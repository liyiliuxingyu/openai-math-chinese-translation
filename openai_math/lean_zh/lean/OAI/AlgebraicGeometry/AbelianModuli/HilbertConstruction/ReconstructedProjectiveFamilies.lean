import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Homogeneous.QuotientFlatness
import OAI.AlgebraicGeometry.HilbertScheme.Presentations.Polynomial.Projective
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 重构的射影族 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-!
由相容的分次关系重构出的实际固有射影族。
各次齐次商都平坦，蕴含射影结构态射平坦，
这一点在其标准齐次仿射坐标图上检验。
-/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {R σ : Type u} [CommRing R]
attribute [local instance] MvPolynomial.gradedAlgebra
variable (D : GradedIdealReconstruction.GradedIdealRelations R σ)

def GradedIdealReconstruction.GradedIdealRelations.projectiveFamily : Over (Spec (CommRingCat.of R)) :=
  Over.mk (HilbertScheme.Presentations.Projective.Flatness.GradedHilbert.projectiveStructureMap (HilbertScheme.Presentations.Homogeneous.Quotient.HomogeneousQuotient.quotientGrading D.toHomogeneousIdeal))

instance GradedIdealReconstruction.GradedIdealRelations.projectiveFamily_proper [Finite σ] : IsProper D.projectiveFamily.hom :=
  HilbertScheme.Presentations.Polynomial.Projective.PolynomialProjective.projectiveQuotient_proper D.toHomogeneousIdeal

def GradedIdealReconstruction.GradedIdealRelations.projectiveFamilyEmbedding : D.projectiveFamily ⟶
    Over.mk (HilbertScheme.Presentations.Projective.Flatness.GradedHilbert.projectiveStructureMap (MvPolynomial.homogeneousSubmodule σ R)) :=
  Over.homMk (HilbertScheme.Presentations.Homogeneous.ProjectiveQuotient.HomogeneousQuotient.projectiveQuotientInclusion D.toHomogeneousIdeal)
    (HilbertScheme.Presentations.Polynomial.Projective.PolynomialProjective.projectiveQuotientInclusion_over D.toHomogeneousIdeal)

instance GradedIdealReconstruction.GradedIdealRelations.projectiveFamilyEmbedding_closed : IsClosedImmersion D.projectiveFamilyEmbedding.left :=
  HilbertScheme.Presentations.Homogeneous.ProjectiveQuotient.HomogeneousQuotient.projectiveQuotientInclusion_isClosedImmersion D.toHomogeneousIdeal

theorem GradedIdealReconstruction.GradedIdealRelations.quotientDegree_flat
    (h : ∀ d, Module.Flat R (MvPolynomial.homogeneousSubmodule σ R d ⧸ D.piece d)) (d : ℕ) :
    Module.Flat R (HilbertScheme.Presentations.Homogeneous.Quotient.HomogeneousQuotient.quotientGrading D.toHomogeneousIdeal d) := by
  have hd : Module.Flat R (MvPolynomial.homogeneousSubmodule σ R d ⧸
      Homogeneous.IdealIncidence.homogeneousDegreeRelations D.toHomogeneousIdeal d) := by
    rw [D.toHomogeneousIdeal_degree]
    exact h d
  exact (Module.Flat.equiv_iff (Homogeneous.QuotientFlatness.homogeneousDegreeQuotientEquiv D.toHomogeneousIdeal d)).mp hd

theorem GradedIdealReconstruction.GradedIdealRelations.projectiveFamily_flat
    (h : ∀ d, Module.Flat R (MvPolynomial.homogeneousSubmodule σ R d ⧸ D.piece d)) :
    Flat D.projectiveFamily.hom := by
  exact HilbertScheme.Presentations.Projective.Flatness.GradedHilbert.projectiveStructureMap_flat
    (HilbertScheme.Presentations.Homogeneous.Quotient.HomogeneousQuotient.quotientGrading D.toHomogeneousIdeal)
    (fun i : σ => HilbertScheme.Presentations.Homogeneous.Quotient.HomogeneousQuotient.gradedQuotientMap D.toHomogeneousIdeal (MvPolynomial.X i))
    (fun i => (HilbertScheme.Presentations.Homogeneous.Quotient.HomogeneousQuotient.gradedQuotientMap D.toHomogeneousIdeal).map_mem
      (MvPolynomial.isHomogeneous_X R i))
    (HilbertScheme.Presentations.Polynomial.Projective.PolynomialProjective.quotient_irrelevant_le_span_variables D.toHomogeneousIdeal)
    0 (fun d _ => D.quotientDegree_flat h d)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
