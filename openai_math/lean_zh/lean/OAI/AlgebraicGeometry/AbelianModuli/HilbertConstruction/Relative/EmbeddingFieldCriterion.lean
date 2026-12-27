import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.PullbackEmbeddingTwisting
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ClosedFamily.IntrinsicPolynomial
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 嵌入的域值点判据 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Relative.EmbeddingFieldCriterion

noncomputable section

/-! 任意基概形的每个域值点上的希尔伯特条件
由实际拉回的嵌入线丛的内在多项式给出。 -/
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
universe u
variable {S : Scheme.{u}} {X : Over S} {n : ℕ}
variable (j : X ⟶ Projective.ProjectivePresentations.projectiveSpaceOver S n) [IsClosedImmersion j.left]
variable [Flat X.hom] [LocallyOfFinitePresentation X.hom]

theorem relativeEmbedding_fieldHilbert_iff
    {K : Type u} [Field K] (x : Spec (.of K) ⟶ S) (P : Polynomial ℚ) :
    HilbertScheme.Presentations.Hilbert.Polynomial.GradedHilbert.HasHilbertPolynomial ((Closed.Families.FlatClosedFamily.ofEmbedding j).affineProjectivePullback x).homogeneousIdeal.toIdeal P ↔
      (((RelativeProjective.TwistingBundle.relativeProjectiveTwistingBundle S n).pullback j.left).pullback (pullback.fst X.hom x)).HasSectionHilbertPolynomial (pullback.snd X.hom x) P :=
  (((Closed.Families.FlatClosedFamily.ofEmbedding j).affineProjectivePullback x).homogeneousIdeal_intrinsicHilbertPolynomial_iff P).trans
    (Line.Bundles.LineBundle.hasSectionHilbertPolynomial_iff_of_overIso (Affine.PullbackEmbeddingTwisting.affinePullbackEmbeddingIso j x)
      ((Closed.Families.FlatClosedFamily.ofEmbedding j).affineProjectivePullback x).twistingBundle
      (((RelativeProjective.TwistingBundle.relativeProjectiveTwistingBundle S n).pullback j.left).pullback (pullback.fst X.hom x))
      (Affine.PullbackEmbeddingTwisting.affinePullbackEmbeddingTwistingIso j x) P)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Relative.EmbeddingFieldCriterion
