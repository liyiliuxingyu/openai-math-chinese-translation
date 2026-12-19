import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Homogeneous.ProjectiveFamilies
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ProjectiveTwisting.TwistingRestriction
import OAI.AlgebraicGeometry.HilbertScheme.Presentations.Projective.IdealEquivalence
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 射影齐次表示 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Closed.ProjectiveHomogeneousPresentation.ClosedProjectiveEmbedding

noncomputable section

/-! 每个射影闭嵌入都有齐次表示，可借此辨认实际限制所得的扭转丛。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry
open OAI.AlgebraicGeometry.HilbertScheme.Presentations.Projective.IdealEquivalence.GradedHilbert

universe u

variable {R : Type u} [CommRing R] {n : ℕ} {X : Over (Spec (.of R))}
variable (i : X ⟶ Projective.ProjectivePresentations.affineProjectiveSpace R n) [IsClosedImmersion i.left]

def ideal : HomogeneousIdeal (HilbertScheme.Presentations.Hilbert.Polynomial.GradedHilbert.grading R n) := HilbertScheme.Presentations.ChartHomogeneousIdeal.GradedHilbert.homogeneousIdealOfSheaf i.left.ker

def presentation : Projective.EmbeddingBaseChange.homogeneousProjectiveFamily (ideal i) ≅ X :=
  EmbeddingKernelIso.closedEmbeddingKernelIso (Projective.EmbeddingBaseChange.homogeneousProjectiveEmbedding (ideal i)) i
    (HilbertScheme.Presentations.Projective.IdealEquivalence.GradedHilbert.projectiveQuotient_homogeneousIdealOfSheaf i.left.ker)

theorem presentation_embedding :
    (presentation i).hom.left ≫ i.left = HilbertScheme.Presentations.Projective.Quotient.GradedHilbert.projectiveQuotientInclusion (ideal i) :=
  congrArg Over.Hom.left (EmbeddingKernelIso.closedEmbeddingKernelIso_embedding
    (Projective.EmbeddingBaseChange.homogeneousProjectiveEmbedding (ideal i)) i
    (HilbertScheme.Presentations.Projective.IdealEquivalence.GradedHilbert.projectiveQuotient_homogeneousIdealOfSheaf i.left.ker))

def twistingIso :
    (((Section.AbsoluteTwistingBundle.affineProjectiveTwistingBundle R n).pullback i.left).pullback
      (presentation i).hom.left).sheaf ≅ (ProjectiveTwisting.Bundle.projectiveTwistingBundle (ideal i) 1).sheaf :=
  (Scheme.Modules.pullbackComp (presentation i).hom.left i.left).app
    (Section.AbsoluteTwistingBundle.affineProjectiveTwistingBundle R n).sheaf ≪≫
  (Scheme.Modules.pullbackCongr (presentation_embedding i)).app
    (Section.AbsoluteTwistingBundle.affineProjectiveTwistingBundle R n).sheaf ≪≫
  ProjectiveTwisting.TwistingRestriction.affineProjectiveTwistingBundle_quotientIso (ideal i)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Closed.ProjectiveHomogeneousPresentation.ClosedProjectiveEmbedding
