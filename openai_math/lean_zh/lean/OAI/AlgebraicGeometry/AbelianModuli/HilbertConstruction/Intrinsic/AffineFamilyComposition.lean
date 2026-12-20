import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Intrinsic.AffineFamilyTransport
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 仿射族态射的复合 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Intrinsic.AffineFamilyComposition

noncomputable section

/-! 把射影族态射转移到内蕴族时，
复合与恒等态射都得以保持。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
universe u
variable {S : Scheme.{u}} {C : Type u} [CommRing C] (n : ℕ)
variable (f : Spec (.of C) ⟶ S)
variable (F G H : HilbertScheme.Presentations.Hilbert.Functor.Family (HilbertScheme.Presentations.Intrinsic.PolynomialAmbient.GradedHilbert.relativeProjectiveOver S n) (Over.mk f))

theorem affineNativeFamilyTransport_trans
    (e : Projective.EmbeddingBaseChange.homogeneousProjectiveFamily (HilbertScheme.Presentations.Affine.IntrinsicHomogeneousCoordinates.GradedHilbert.affineNativeHomogeneousIdeal n f F) ≅
      Projective.EmbeddingBaseChange.homogeneousProjectiveFamily (HilbertScheme.Presentations.Affine.IntrinsicHomogeneousCoordinates.GradedHilbert.affineNativeHomogeneousIdeal n f G))
    (e' : Projective.EmbeddingBaseChange.homogeneousProjectiveFamily (HilbertScheme.Presentations.Affine.IntrinsicHomogeneousCoordinates.GradedHilbert.affineNativeHomogeneousIdeal n f G) ≅
      Projective.EmbeddingBaseChange.homogeneousProjectiveFamily (HilbertScheme.Presentations.Affine.IntrinsicHomogeneousCoordinates.GradedHilbert.affineNativeHomogeneousIdeal n f H)) :
    AffineFamilyTransport.affineNativeFamilyTransport n f F G e ≪≫ AffineFamilyTransport.affineNativeFamilyTransport n f G H e' =
      AffineFamilyTransport.affineNativeFamilyTransport n f F H (e ≪≫ e') := by
  simp only [AffineFamilyTransport.affineNativeFamilyTransport, Iso.trans_assoc, Iso.self_symm_id_assoc]

theorem affineNativeFamilyTransport_refl :
    AffineFamilyTransport.affineNativeFamilyTransport n f F F (Iso.refl _) = Iso.refl _ := by
  simp only [AffineFamilyTransport.affineNativeFamilyTransport, Iso.refl_trans, Iso.symm_self_id]

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Intrinsic.AffineFamilyComposition
