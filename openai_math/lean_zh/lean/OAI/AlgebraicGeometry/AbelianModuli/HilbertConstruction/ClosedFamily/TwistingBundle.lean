import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ProjectiveTwisting.TwistingRestriction
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ClosedFamily.HomogeneousCoordinates
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 扭转丛 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 平坦射影闭族的典范齐次表示给出环境扭转丛的限制与商上的 O(1) 之间的同构。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {R : Type u} [CommRing R] {n : ℕ} (F : Closed.Families.FlatClosedFamily (Projective.ProjectivePresentations.affineProjectiveSpace R n))

theorem Closed.Families.FlatClosedFamily.homogeneousFamilyIso_embedding :
    F.homogeneousFamilyIso.hom ≫ F.inclusion = Projective.EmbeddingBaseChange.homogeneousProjectiveEmbedding F.homogeneousIdeal :=
  Closed.EmbeddingKernelIso.closedEmbeddingKernelIso_embedding (Projective.EmbeddingBaseChange.homogeneousProjectiveEmbedding F.homogeneousIdeal) F.inclusion
    F.homogeneousIdeal_kernel

def Closed.Families.FlatClosedFamily.twistingBundle : Line.Bundles.LineBundle F.scheme.left :=
  (Section.AbsoluteTwistingBundle.affineProjectiveTwistingBundle R n).pullback F.inclusion.left

def Closed.Families.FlatClosedFamily.homogeneousTwistingBundleIso :
    (F.twistingBundle.pullback F.homogeneousFamilyIso.hom.left).sheaf ≅
      (ProjectiveTwisting.Bundle.projectiveTwistingBundle F.homogeneousIdeal 1).sheaf := by
  have he : F.homogeneousFamilyIso.hom.left ≫ F.inclusion.left =
      HilbertScheme.Presentations.Projective.Quotient.GradedHilbert.projectiveQuotientInclusion F.homogeneousIdeal := congrArg Over.Hom.left F.homogeneousFamilyIso_embedding
  exact (Scheme.Modules.pullbackComp F.homogeneousFamilyIso.hom.left F.inclusion.left).app
      (Section.AbsoluteTwistingBundle.affineProjectiveTwistingBundle R n).sheaf ≪≫
    (Scheme.Modules.pullbackCongr he).app (Section.AbsoluteTwistingBundle.affineProjectiveTwistingBundle R n).sheaf ≪≫
    ProjectiveTwisting.TwistingRestriction.affineProjectiveTwistingBundle_quotientIso F.homogeneousIdeal

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
