import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Smooth.GraphLocalPolynomial
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Relative.IntrinsicBoundedHomDetection
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 同态在局部换基后的域值检测 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Relative.LocalHomFieldDetection

noncomputable section

/-! 沿任意局部环换基后，可通过域值拉回检测固定的诺特阿贝尔族之间的同态。由实际的光滑图像构造图像的共同界。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
open _root_.CategoryTheory.MonoidalCategory
universe u

theorem relativeLocalAbelianHom_eq_of_fieldPullbacks
    {S : Scheme.{u}} [IsNoetherian S] {g h n : ℕ}
    (A : Abelian.Schemes.AbelianScheme g S) (B : Abelian.Schemes.AbelianScheme h S)
    (j : A.scheme ⊗ B.scheme ⟶ Projective.ProjectivePresentations.projectiveSpaceOver S n) [IsClosedImmersion j.left]
    {R : Type u} [CommRing R] [IsLocalRing R] (b : Spec (.of R) ⟶ S)
    (f q : (A.pullback b).scheme ⟶ (B.pullback b).scheme) [hfMon : IsMonHom f] [hqMon : IsMonHom q]
    (h : ∀ (K : Type u) [Field K] (s : Spec (.of K) ⟶ Spec (.of R)),
      (Over.pullback s).map f = (Over.pullback s).map q) : f = q := by
  have : Smooth ((Over.pullback b).obj A.scheme).hom :=
    inferInstanceAs (Smooth (A.pullback b).scheme.hom)
  have : IsSeparated ((Over.pullback b).obj B.scheme).hom :=
    inferInstanceAs (IsSeparated (B.pullback b).scheme.hom)
  have hj : IsClosedImmersion (RelativeProjective.GraphRecovery.relativeProjectiveGraphEmbedding b j).left :=
    RelativeProjective.GraphRecovery.relativeProjectiveGraphEmbedding_closed b j
  obtain ⟨P, hf⟩ := HilbertConstruction.Smooth.GraphLocalPolynomial.smoothGraph_exists_localHilbertPolynomial (RelativeProjective.GraphRecovery.relativeProjectiveGraphEmbedding b j) f
  have hq : Embedded.GraphHilbertBaseChange.HasEmbeddedGraphHilbertPolynomial (RelativeProjective.GraphRecovery.relativeProjectiveGraphEmbedding b j) P q :=
    hf.of_fieldPullback_eq (RelativeProjective.GraphRecovery.relativeProjectiveGraphEmbedding b j) P h
  exact IntrinsicBoundedHomDetection.relativeNativeBoundedAbelianHom_eq_of_fieldPullbacks A B j P (Over.mk b) f q hf hq h

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Relative.LocalHomFieldDetection
