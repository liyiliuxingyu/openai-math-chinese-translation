import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.EmbeddingBaseChange
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Closed.EmbeddingKernelIso
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 射影族 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Homogeneous.ProjectiveFamilies

noncomputable section

/-! 系数底概形上的齐次射影商及其与嵌入相容的理想层同构。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {R : Type u} [CommRing R] {n : ℕ}
variable (I : HomogeneousIdeal (HilbertScheme.Presentations.Hilbert.Polynomial.GradedHilbert.grading R n))

instance homogeneousProjectiveEmbedding_closed : IsClosedImmersion (Projective.EmbeddingBaseChange.homogeneousProjectiveEmbedding I).left :=
  HilbertScheme.Presentations.Projective.Quotient.GradedHilbert.projectiveQuotientInclusion_isClosedImmersion I

def homogeneousProjectiveFamilyIso (J : HomogeneousIdeal (HilbertScheme.Presentations.Hilbert.Polynomial.GradedHilbert.grading R n))
    (h : (HilbertScheme.Presentations.Projective.Quotient.GradedHilbert.projectiveQuotientInclusion I).ker = (HilbertScheme.Presentations.Projective.Quotient.GradedHilbert.projectiveQuotientInclusion J).ker) :
    Projective.EmbeddingBaseChange.homogeneousProjectiveFamily I ≅ Projective.EmbeddingBaseChange.homogeneousProjectiveFamily J :=
  Closed.EmbeddingKernelIso.closedEmbeddingKernelIso (Projective.EmbeddingBaseChange.homogeneousProjectiveEmbedding I) (Projective.EmbeddingBaseChange.homogeneousProjectiveEmbedding J) h

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Homogeneous.ProjectiveFamilies
