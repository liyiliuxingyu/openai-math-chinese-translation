import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.QuotientCoefficientMap
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Localization.Module
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 基的系数转移 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Localized.BasisCoefficientTransport

noncomputable section

/-! 主局部化上的一组基可经由任意进一步的系数代数转移。
这种张量转移所用的整体系数映射
恰为仿射坐标点所具有的映射。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped TensorProduct
universe u v w

def localizedModuleBasis_baseChange
    {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
    (r : R) (B : Type w) [CommRing B] [Algebra R B]
    [Algebra (Localization.Away r) B] [IsScalarTower R (Localization.Away r) B]
    {ι : Type*} (b : Module.Basis ι (Localization.Away r) (LocalizedModule.Away r M)) :
    Module.Basis ι B (B ⊗[R] M) :=
  ((b.map (LocalizedModule.equivTensorProduct (Submonoid.powers r) M)).baseChange B).map
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R (Localization.Away r) B B M)

theorem affineCoordinateMap_appTop
    {S : Scheme.{u}} [IsAffine S] {B : Type u} [CommRing B] (φ : Γ(S, ⊤) →+* B) :
    (Affine.QuotientCoefficientMap.affineCoordinateMap φ).appTop.hom = (Scheme.ΓSpecIso (.of B)).inv.hom.comp φ := by
  apply RingHom.ext
  intro r
  apply (Scheme.ΓSpecIso (.of B)).commRingCatIsoToRingEquiv.injective
  have h := RingHom.congr_fun (Affine.QuotientCoefficientMap.specBaseCoefficientMap_affineCoordinateMap φ) r
  exact h.trans ((Scheme.ΓSpecIso (.of B)).commRingCatIsoToRingEquiv.apply_symm_apply (φ r)).symm

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Localized.BasisCoefficientTransport
