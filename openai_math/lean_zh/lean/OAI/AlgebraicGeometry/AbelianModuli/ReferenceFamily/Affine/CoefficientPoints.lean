import OAI.AlgebraicGeometry.HilbertScheme.Presentations.Projective.Point
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 系数点 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Affine.CoefficientPoints

noncomputable section

/-! 每个到某个环的系数同态都确定仿射概形的一个实际点，
该点的系数映射恰好就是给定的同态。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u
variable (X : Scheme.{u}) [IsAffine X] {C : Type u} [CommRing C]
  (φ : Γ(X, ⊤) →+* C)

def affineCoefficientPoint : Spec (.of C) ⟶ X :=
  Spec.map (CommRingCat.ofHom φ) ≫ inv X.toSpecΓ

theorem affineCoefficientPoint_coefficients :
    HilbertScheme.Presentations.PointCoefficients.schemePointCoefficientMap (affineCoefficientPoint X φ) = φ := by
  have h : CommRingCat.ofHom (HilbertScheme.Presentations.PointCoefficients.schemePointCoefficientMap (affineCoefficientPoint X φ)) =
      CommRingCat.ofHom φ := by
    apply Spec.map_injective
    rw [HilbertScheme.Presentations.Projective.Point.schemePointCoefficientMap_spec]
    change (Spec.map (CommRingCat.ofHom φ) ≫ inv X.toSpecΓ) ≫ X.toSpecΓ = _
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  exact congrArg CommRingCat.Hom.hom h

omit [IsAffine X] in
theorem schemePointCoefficientMap_preimage (q : Spec (.of C) ⟶ X) :
    (Spec.preimage (q ≫ X.toSpecΓ)).hom = HilbertScheme.Presentations.PointCoefficients.schemePointCoefficientMap q := by
  have h : Spec.preimage (q ≫ X.toSpecΓ) =
      CommRingCat.ofHom (HilbertScheme.Presentations.PointCoefficients.schemePointCoefficientMap q) := by
    apply Spec.map_injective
    rw [Spec.map_preimage, HilbertScheme.Presentations.Projective.Point.schemePointCoefficientMap_spec]
  exact congrArg CommRingCat.Hom.hom h

end

end OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Affine.CoefficientPoints
