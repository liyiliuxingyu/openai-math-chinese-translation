import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Proper.IntegralAffineMaps
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Open.RangeCriterion
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 像落在仿射开集时的常值性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Proper.AffineRangeConstants

noncomputable section

/-! 从代数闭域上的固有整概形出发的映射，若其像包含在一个仿射开集中，则为常值映射。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {K : Type u} [Field K] [IsAlgClosed K] {X Y : Scheme.{u}}

theorem properIntegral_map_constant_of_affine_range (p : X ⟶ Spec (.of K))
    [IsIntegral X] [UniversallyClosed p] (f : X ⟶ Y) (U : Y.Opens) (hU : IsAffineOpen U)
    (hf : f ⁻¹ᵁ U = ⊤) : ∃ a : Spec (.of K) ⟶ Y, p ≫ a = f := by
  have hr : Set.range f ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    exact (Open.RangeCriterion.range_subset_open_iff_preimage_eq_top f U).mpr hf
  let q := IsOpenImmersion.lift U.ι f hr
  have : IsAffine U.toScheme := hU
  obtain ⟨a, ha, _⟩ := IntegralAffineMaps.properIntegral_affineFactorization p q
  exact ⟨a ≫ U.ι, (Category.assoc _ _ _).symm.trans
    ((congrArg (fun b => b ≫ U.ι) ha).trans (IsOpenImmersion.lift_fac _ _ _))⟩

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Proper.AffineRangeConstants
