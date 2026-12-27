import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.EmbeddingFrameCriterion
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Coefficient.SectionBundleTransport
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 标架变换 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Section.FrameChanges

noncomputable section

/-! 同构线丛的两个完备截面族相差一个实际的
可逆系数变换。此变换与截面映射相容，
其逆可显式给出。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
universe u v w
variable {X : Scheme.{u}} {R : Type u} [CommRing R] {ι : Type v} {κ : Type w}
variable (c : R →+* Γ(X, ⊤)) {M Q : X.Modules}
variable (s : ι → (Line.Bundles.structureModule X ⟶ M)) (t : κ → (Line.Bundles.structureModule X ⟶ Q))
variable (hs : Function.Bijective (Coefficient.SectionFrameCriterion.coefficientSectionLinearCombination c M s))
variable (ht : Function.Bijective (Coefficient.SectionFrameCriterion.coefficientSectionLinearCombination c Q t))
variable (e : M ≅ Q)

def completeSectionFrameChange : (ι →₀ R) ≃ₗ[R] (κ →₀ R) :=
  (LinearEquiv.ofBijective (Coefficient.SectionFrameCriterion.coefficientSectionLinearCombination c M s) hs).trans
    ((Coefficient.SectionBundleTransport.coefficientBundleSectionEquiv c e).trans
      (LinearEquiv.ofBijective (Coefficient.SectionFrameCriterion.coefficientSectionLinearCombination c Q t) ht).symm)

theorem completeSectionFrameChange_commutes (a : ι →₀ R) :
    Coefficient.SectionFrameCriterion.coefficientSectionLinearCombination c Q t (completeSectionFrameChange c s t hs ht e a) =
      Coefficient.SectionBundleTransport.coefficientBundleSectionEquiv c e (Coefficient.SectionFrameCriterion.coefficientSectionLinearCombination c M s a) :=
  (LinearEquiv.ofBijective (Coefficient.SectionFrameCriterion.coefficientSectionLinearCombination c Q t) ht).apply_symm_apply _

theorem completeSectionFrameChange_inverse (a : ι →₀ R) :
    (completeSectionFrameChange c s t hs ht e).symm
      (completeSectionFrameChange c s t hs ht e a) = a :=
  (completeSectionFrameChange c s t hs ht e).symm_apply_apply a

theorem completeSectionFrameChange_single (i : ι) :
    Coefficient.SectionFrameCriterion.coefficientSectionLinearCombination c Q t
      (completeSectionFrameChange c s t hs ht e (Finsupp.single i 1)) =
    Coefficient.RingSectionBasis.coefficientRingSectionAddEquiv c Q (s i ≫ e.hom) := by
  exact (completeSectionFrameChange_commutes c s t hs ht e _).trans
    ((congrArg (Coefficient.SectionBundleTransport.coefficientBundleSectionEquiv c e)
      (Coefficient.SectionFrameCriterion.coefficientSectionLinearCombination_single c M s i)).trans
        (Coefficient.SectionBundleTransport.coefficientRingSectionAddEquiv_postcomp c e.hom (s i)).symm)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Section.FrameChanges
