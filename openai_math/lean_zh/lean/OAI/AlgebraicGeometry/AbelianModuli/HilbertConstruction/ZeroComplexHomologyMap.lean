import Mathlib.Algebra.Homology.ShortComplex.Preadditive
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 零微分复形的同调映射 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ZeroComplexHomologyMap.LocalSectionLifting

noncomputable section

/-! 对于微分为零的复形，同调上的单射性就是中间映射的单射性。 -/

open _root_.CategoryTheory

variable {C : Type*} [Category* C] [Preadditive C]
    {S T : ShortComplex C} [S.HasHomology] [T.HasHomology]

theorem zeroShortComplex_middle_mono (φ : S ⟶ T)
    (hfS : S.f = 0) (hgS : S.g = 0) (hfT : T.f = 0) (hgT : T.g = 0)
    [Mono (ShortComplex.homologyMap φ)] : Mono φ.τ₂ := by
  let D := ShortComplex.LeftHomologyMapData.ofZeros φ hfS hgS hfT hgT
  let eS : S.homology ≅ S.X₂ := (ShortComplex.LeftHomologyData.ofZeros S hfS hgS).homologyIso
  let eT : T.homology ≅ T.X₂ := (ShortComplex.LeftHomologyData.ofZeros T hfT hgT).homologyIso
  have he : φ.τ₂ = eS.inv ≫ ShortComplex.homologyMap φ ≫ eT.hom := by
    rw [D.homologyMap_eq]
    change φ.τ₂ = eS.inv ≫ (eS.hom ≫ φ.τ₂ ≫ eT.inv) ≫ eT.hom
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [he]
  infer_instance

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ZeroComplexHomologyMap.LocalSectionLifting
