import Mathlib.RingTheory.Localization.Basic
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Localized.BasisCoefficientTransport
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Flat.LineBundleLocalization
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 坐标的局部化 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.CoordinateLocalization

noncomputable section

/-! 实际的仿射局部化点的整体系数代数
就是指定的局部化。由此可把截面局部化定理
应用于这个具体的概形态射。 -/
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
universe u
variable {S : Scheme.{u}} [IsAffine S]

theorem affineCoordinateLocalization_global
    (T : Submonoid Γ(S, ⊤)) (B : Type u) [CommRing B] [Algebra Γ(S, ⊤) B] [IsLocalization T B] :
    IsLocalization T (TensorSectionComparison.morphismGlobalAlgebra (QuotientCoefficientMap.affineCoordinateMap (algebraMap Γ(S, ⊤) B))) := by
  let q := QuotientCoefficientMap.affineCoordinateMap (algebraMap Γ(S, ⊤) B)
  let e : B ≃ₐ[Γ(S, ⊤)] TensorSectionComparison.morphismGlobalAlgebra q :=
    { (Scheme.ΓSpecIso (.of B)).commRingCatIsoToRingEquiv.symm with
      commutes' := fun r => (RingHom.congr_fun
        (Localized.BasisCoefficientTransport.affineCoordinateMap_appTop (algebraMap Γ(S, ⊤) B)) r).symm }
  exact IsLocalization.isLocalization_of_algEquiv T e

theorem affineCoordinateLocalization_sections
    {X : Scheme.{u}} [CompactSpace X] [IsAffineHom (pullback.diagonal (terminal.from X))]
    (f : X ⟶ S) (L : Line.Bundles.LineBundle X) (T : Submonoid Γ(S, ⊤))
    (B : Type u) [CommRing B] [Algebra Γ(S, ⊤) B] [IsLocalization T B] :
    IsLocalizedModule T
      ((Coefficient.PullbackSectionMap.coefficientPullbackSectionPresheafMap
        (pullback.fst f (QuotientCoefficientMap.affineCoordinateMap (algebraMap Γ(S, ⊤) B))) f.appTop.hom L.sheaf).app (.op ⊤)).hom := by
  have := affineCoordinateLocalization_global T B
  exact Flat.LineBundleLocalization.localized_lineBundle_section_pullback
    (IsPullback.of_hasPullback f (QuotientCoefficientMap.affineCoordinateMap (algebraMap Γ(S, ⊤) B))) L T

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.CoordinateLocalization
