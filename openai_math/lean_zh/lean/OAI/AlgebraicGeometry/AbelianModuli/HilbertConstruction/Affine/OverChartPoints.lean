import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Grassmann.OverlapSchemePoints
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 基概形上坐标图的点 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.OverChartPoints

noncomputable section

/-! 对基概形上的任意仿射概形，给出商坐标图以及重叠部分的分类。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable (R : Type u) [CommRing R]

/-- 底谱上仿射概形的坐标代数。 -/
def affineOverAlgebra (T : Over (Spec (CommRingCat.of R))) [IsAffine T.left] : CommAlgCat.{u} R := by
  letI : Algebra R Γ(T.left, ⊤) :=
    (Spec.fullyFaithful.preimage (T.left.isoSpec.inv ≫ T.hom)).unop.hom.toAlgebra
  exact CommAlgCat.of R Γ(T.left, ⊤)

/-- 典范仿射表示，写成底谱上的一个同构。 -/
def affineOverIso (T : Over (Spec (CommRingCat.of R))) [IsAffine T.left] :
    T ≅ (algSpec (CommRingCat.of R)).obj (Opposite.op (affineOverAlgebra R T)) := by
  refine Over.isoMk T.left.isoSpec ?_
  change T.left.isoSpec.hom ≫
    Spec.map (Spec.fullyFaithful.preimage (T.left.isoSpec.inv ≫ T.hom)).unop = T.hom
  have h := Spec.fullyFaithful.map_preimage (T.left.isoSpec.inv ≫ T.hom)
  exact (congrArg (fun f => T.left.isoSpec.hom ≫ f) h).trans
    (by simp only [Iso.hom_inv_id_assoc])

/-- 源为任意仿射概形的仿射商坐标图的点。 -/
def affineOverGrassmannChartHomEquiv (k l : ℕ)
    (T : Over (Spec (CommRingCat.of R))) [IsAffine T.left] :
    (T ⟶ Grassmann.AffineCharts.grassmannAffineChart R k l) ≃
      Grassmann.Charts.GrassmannChart (affineOverAlgebra R T) (Fin l → affineOverAlgebra R T) k :=
  (affineOverIso R T).homCongr (Iso.refl _) |>.trans
    (Grassmann.AffineCharts.grassmannAffineChartHomEquiv R k l (affineOverAlgebra R T))

/-- 源为任意仿射概形的主开重叠部分的点。 -/
def affineOverGrassmannOverlapHomEquiv {k l : ℕ} (τ : Equiv.Perm (Fin k ⊕ Fin l))
    (T : Over (Spec (CommRingCat.of R))) [IsAffine T.left] :
    (T ⟶ Grassmann.OverlapSchemes.grassmannOverlapScheme R τ) ≃ LocalizationChartParameters.GrassmannOverlapPoint τ (affineOverAlgebra R T) :=
  (affineOverIso R T).homCongr (Iso.refl _) |>.trans
    (Grassmann.OverlapSchemes.grassmannOverlapSchemeHomEquiv R τ (affineOverAlgebra R T))

/-- 对于任意仿射源，重叠部分的包含映射忘掉另一标架所满足的条件。 -/
theorem affineOverGrassmannOverlapι_points {k l : ℕ} (τ : Equiv.Perm (Fin k ⊕ Fin l))
    {T : Over (Spec (CommRingCat.of R))} [IsAffine T.left] (f : T ⟶ Grassmann.OverlapSchemes.grassmannOverlapScheme R τ) :
    affineOverGrassmannChartHomEquiv R k l T (f ≫ Grassmann.OverlapSchemes.grassmannOverlapι R τ) =
      (affineOverGrassmannOverlapHomEquiv R τ T f).val := by
  simpa only [affineOverGrassmannChartHomEquiv, affineOverGrassmannOverlapHomEquiv,
    Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_hom, Category.comp_id, Category.assoc] using
    Grassmann.OverlapSchemePoints.grassmannOverlapι_points R τ ((affineOverIso R T).inv ≫ f)

/-- 对于任意仿射源，重叠部分的同构进行标架变换。 -/
theorem affineOverGrassmannOverlapIso_points {k l : ℕ} (τ : Equiv.Perm (Fin k ⊕ Fin l))
    {T : Over (Spec (CommRingCat.of R))} [IsAffine T.left] (f : T ⟶ Grassmann.OverlapSchemes.grassmannOverlapScheme R τ) :
    affineOverGrassmannOverlapHomEquiv R τ.symm T (f ≫ (Grassmann.OverlapIsomorphisms.grassmannOverlapSchemeIso R τ).hom) =
      Grassmann.OverlapEquivalence.grassmannOverlapPointEquiv τ (affineOverGrassmannOverlapHomEquiv R τ T f) := by
  simpa only [affineOverGrassmannOverlapHomEquiv, Equiv.trans_apply, Iso.homCongr_apply,
    Iso.refl_hom, Category.comp_id, Category.assoc] using
    Grassmann.OverlapSchemePoints.grassmannOverlapSchemeIso_points R τ ((affineOverIso R T).inv ≫ f)

/-- 另一包含映射是先作坐标转换再忘掉重叠条件所得的复合。 -/
theorem affineOverGrassmannAlternateι_points {k l : ℕ} (τ : Equiv.Perm (Fin k ⊕ Fin l))
    {T : Over (Spec (CommRingCat.of R))} [IsAffine T.left] (f : T ⟶ Grassmann.OverlapSchemes.grassmannOverlapScheme R τ) :
    affineOverGrassmannChartHomEquiv R k l T (f ≫ Grassmann.OverlapIsomorphisms.grassmannOverlapAlternateι R τ) =
      (Grassmann.OverlapEquivalence.grassmannOverlapPointEquiv τ (affineOverGrassmannOverlapHomEquiv R τ T f)).val := by
  calc
    _ = (affineOverGrassmannOverlapHomEquiv R τ.symm T
        (f ≫ (Grassmann.OverlapIsomorphisms.grassmannOverlapSchemeIso R τ).hom)).val := by
      simpa only [Grassmann.OverlapIsomorphisms.grassmannOverlapAlternateι, Category.assoc] using
        affineOverGrassmannOverlapι_points R τ.symm (f ≫ (Grassmann.OverlapIsomorphisms.grassmannOverlapSchemeIso R τ).hom)
    _ = _ := congrArg (fun c : LocalizationChartParameters.GrassmannOverlapPoint τ.symm (affineOverAlgebra R T) => c.val)
      (affineOverGrassmannOverlapIso_points R τ f)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.OverChartPoints
