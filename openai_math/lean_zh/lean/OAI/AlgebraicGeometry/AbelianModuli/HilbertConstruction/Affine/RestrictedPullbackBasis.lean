import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.GeometricSections
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.OpenModule.PullbackSquare
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Open.RestrictedSectionBases
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 限制后的拉回基 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.RestrictedPullbackBasis

noncomputable section

/-! 原像开集上的比较层的一组实际的基给出原层截面作仿射标量扩张后的一组基。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry TensorProduct
universe u
variable {X Y : Scheme.{u}} (f : Y ⟶ X) (U : X.Opens)
    [IsAffine U.toScheme] [IsAffine (f ⁻¹ᵁ U).toScheme]
    (M : X.Modules) [M.IsQuasicoherent] (Q : Y.Modules)

def affineRestrictedPullbackBasis
    (e : (Scheme.Modules.pullback f).obj M ≅ Q)
    (basis : Γ(Q, f ⁻¹ᵁ U) ≃ₗ[Γ(Y, f ⁻¹ᵁ U)] Γ(Y, f ⁻¹ᵁ U)) :
    letI : Algebra Γ(U.toScheme, ⊤) Γ((f ⁻¹ᵁ U).toScheme, ⊤) :=
      (f ∣_ U).appTop.hom.toAlgebra
    Γ((f ⁻¹ᵁ U).toScheme, ⊤) ⊗[Γ(U.toScheme, ⊤)] Γ(M.restrict U.ι, ⊤) ≃ₗ[
      Γ((f ⁻¹ᵁ U).toScheme, ⊤)] Γ((f ⁻¹ᵁ U).toScheme, ⊤) := by
  letI : Algebra Γ(U.toScheme, ⊤) Γ((f ⁻¹ᵁ U).toScheme, ⊤) :=
    (f ∣_ U).appTop.hom.toAlgebra
  let comparison : (Scheme.Modules.pullback (f ∣_ U)).obj (M.restrict U.ι) ≅
      Q.restrict (f ⁻¹ᵁ U).ι :=
    (OpenModule.PullbackSquare.OpenPullbackSquare.adjointPullbackSquare f U).app M ≪≫
      (Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).mapIso e
  exact (GeometricSections.AffineGeometricSections.iso (f ∣_ U) (M.restrict U.ι)).toLinearEquiv ≪≫ₗ
    ((SectionAdjunction.AffineSectionAdjunction.sections (f ⁻¹ᵁ U).toScheme).mapIso comparison).toLinearEquiv ≪≫ₗ
      Open.RestrictedSectionBases.moduleRestrictTopBasisEquiv Q (f ⁻¹ᵁ U) basis

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.RestrictedPullbackBasis
