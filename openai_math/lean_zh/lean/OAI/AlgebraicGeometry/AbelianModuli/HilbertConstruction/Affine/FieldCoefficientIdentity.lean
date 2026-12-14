import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.FieldPointCoordinates
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Coefficient.ModulePresheaf
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 域上系数作用的等式 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.FieldCoefficientIdentity

noncomputable section

/-! Spec K 上仿射概形的典范坐标代数所带的标量作用
恰由其结构态射给出。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
universe u

theorem schemeCoefficientMap_Spec_map {K : Type u} [CommRing K]
    {X : Scheme.{u}} [IsAffine X] (p : X ⟶ Spec (.of K)) :
    Spec.map (CommRingCat.ofHom (Coefficient.ModulePresheaf.schemeCoefficientMap p)) = X.isoSpec.inv ≫ p := by
  change Spec.map ((Scheme.ΓSpecIso (.of K)).inv ≫ p.appTop) = _
  rw [Spec.map_comp, ← Scheme.isoSpec_Spec_inv]
  exact Scheme.isoSpec_inv_naturality p

theorem affineOverAlgebra_algebraMap {K : Type u} [CommRing K]
    (M : Over (Spec (.of K))) [IsAffine M.left] :
    algebraMap K (OverChartPoints.affineOverAlgebra K M) = Coefficient.ModulePresheaf.schemeCoefficientMap M.hom := by
  change (Spec.fullyFaithful.preimage (M.left.isoSpec.inv ≫ M.hom)).unop.hom = Coefficient.ModulePresheaf.schemeCoefficientMap M.hom
  have h : (Spec.fullyFaithful.preimage (M.left.isoSpec.inv ≫ M.hom)).unop =
      CommRingCat.ofHom (Coefficient.ModulePresheaf.schemeCoefficientMap M.hom) := by
    apply Spec.map_injective
    exact (Spec.fullyFaithful.map_preimage (M.left.isoSpec.inv ≫ M.hom)).trans
      (schemeCoefficientMap_Spec_map M.hom).symm
  exact congrArg CommRingCat.Hom.hom h

def affineOverAlgebraCoefficientEquiv {K : Type u} [CommRing K]
    (M : Over (Spec (.of K))) [IsAffine M.left] :
    let : Algebra K Γ(M.left, ⊤) := (Coefficient.ModulePresheaf.schemeCoefficientMap M.hom).toAlgebra;
    OverChartPoints.affineOverAlgebra K M ≃ₐ[K] Γ(M.left, ⊤) := by
  let : Algebra K Γ(M.left, ⊤) := (Coefficient.ModulePresheaf.schemeCoefficientMap M.hom).toAlgebra
  exact { RingEquiv.refl Γ(M.left, ⊤) with
    commutes' r := DFunLike.congr_fun (affineOverAlgebra_algebraMap M) r }

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.FieldCoefficientIdentity
