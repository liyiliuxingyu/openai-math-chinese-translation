import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.ParameterVanishingIdeal
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 有理点理想 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.RationalPointIdeal

noncomputable section

/-! 仿射概形的有理截面确定其实际的极大坐标理想，以及从相应商到基域的典范同构。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
universe u
variable {T : Scheme.{u}} [IsAffine T]

theorem affineCoordinateMap_specBaseCoefficientMap
    {B : Type u} [CommRing B] (j : Spec (.of B) ⟶ T) :
    QuotientCoefficientMap.affineCoordinateMap (HilbertConstruction.Spec.CoefficientCechComparison.specBaseCoefficientMap j) = j := by
  dsimp only [QuotientCoefficientMap.affineCoordinateMap]
  rw [QuotientCoefficientMap.specBaseCoefficientMap_specMap, Category.assoc, T.isoSpec.hom_inv_id, Category.comp_id]

def affineRationalPointIdeal {K : Type u} [Field K] (z : Spec (.of K) ⟶ T) : Ideal Γ(T, ⊤) :=
  (T.isoSpec.hom (z (IsLocalRing.closedPoint K))).asIdeal

theorem affineRationalPointIdeal_eq_kernel
    {K : Type u} [Field K] (z : Spec (.of K) ⟶ T) :
    affineRationalPointIdeal z = RingHom.ker (HilbertConstruction.Spec.CoefficientCechComparison.specBaseCoefficientMap z) := by
  have h := ParameterVanishingIdeal.affineCoordinateMap_closedPoint_ideal (HilbertConstruction.Spec.CoefficientCechComparison.specBaseCoefficientMap z)
  rwa [affineCoordinateMap_specBaseCoefficientMap] at h

theorem affineRationalPoint_coefficient_surjective
    {K : Type u} [Field K] (p : T ⟶ Spec (.of K)) (z : Spec (.of K) ⟶ T)
    (hz : z ≫ p = 𝟙 _) : Function.Surjective (HilbertConstruction.Spec.CoefficientCechComparison.specBaseCoefficientMap z) := by
  have : IsClosedImmersion z := isClosedImmersion_of_comp_eq_id p z hz
  exact HilbertConstruction.Spec.CoefficientCechComparison.specBaseCoefficientMap_surjective z

theorem affineRationalPointIdeal_isMaximal
    {K : Type u} [Field K] (p : T ⟶ Spec (.of K)) (z : Spec (.of K) ⟶ T)
    (hz : z ≫ p = 𝟙 _) : (affineRationalPointIdeal z).IsMaximal := by
  rw [affineRationalPointIdeal_eq_kernel]
  exact RingHom.ker_isMaximal_of_surjective _ (affineRationalPoint_coefficient_surjective p z hz)

def affineRationalPointQuotientEquiv
    {K : Type u} [Field K] (p : T ⟶ Spec (.of K)) (z : Spec (.of K) ⟶ T)
    (hz : z ≫ p = 𝟙 _) : (Γ(T, ⊤) ⧸ affineRationalPointIdeal z) ≃+* K := by
  rw [affineRationalPointIdeal_eq_kernel]
  exact (HilbertConstruction.Spec.CoefficientCechComparison.specBaseCoefficientMap z).quotientKerEquivOfSurjective
    (affineRationalPoint_coefficient_surjective p z hz)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.RationalPointIdeal
