import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LocalizationChartParameters
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Grassmann.AffineCharts
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 交叠概形 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Grassmann.OverlapSchemes

noncomputable section

/-! 表示 Grassmann 坐标图交叠部分的具体主开子概形。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable (R : Type u) [CommRing R] {k l : ℕ} (τ : Equiv.Perm (Fin k ⊕ Fin l))

/-- 将万有行列式可逆化，即得交叠部分的坐标代数。 -/
def grassmannOverlapCoordinateAlgebra : CommAlgCat.{u} R :=
  CommAlgCat.of R (Localization.Away (Chart.OverlapDeterminants.chartOverlapPolynomial R τ))

/-- 由同时落在两个商坐标图内的点构成的具体仿射概形。 -/
def grassmannOverlapScheme : Over (Spec (CommRingCat.of R)) :=
  (algSpec (CommRingCat.of R)).obj (Opposite.op (grassmannOverlapCoordinateAlgebra R τ))

/-- 交叠部分到原商坐标图中的包含。 -/
def grassmannOverlapι : grassmannOverlapScheme R τ ⟶ AffineCharts.grassmannAffineChart R k l :=
  (algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom
    (Algebra.algHom R (MvPolynomial (Fin k × Fin l) R)
      (Localization.Away (Chart.OverlapDeterminants.chartOverlapPolynomial R τ)))).op

/-- 这一包含确为概形的开浸入。 -/
instance grassmannOverlapι_isOpenImmersion : IsOpenImmersion (grassmannOverlapι R τ).left :=
  inferInstanceAs (IsOpenImmersion (Spec.map (CommRingCat.ofHom
    (algebraMap (MvPolynomial (Fin k × Fin l) R) (Localization.Away (Chart.OverlapDeterminants.chartOverlapPolynomial R τ))))))

/-- 其像恰为交叠行列式可逆的主开集。 -/
theorem grassmannOverlapι_opensRange :
    (grassmannOverlapι R τ).left.opensRange = PrimeSpectrum.basicOpen (Chart.OverlapDeterminants.chartOverlapPolynomial R τ) :=
  Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of (MvPolynomial (Fin k × Fin l) R)) _

/-- 到具体交叠概形的映射恰好分类交叠部分的商点。 -/
def grassmannOverlapSchemeHomEquiv (A : CommAlgCat.{u} R) :
    ((algSpec (CommRingCat.of R)).obj (Opposite.op A) ⟶ grassmannOverlapScheme R τ) ≃
      LocalizationChartParameters.GrassmannOverlapPoint τ A :=
  (algSpec.fullyFaithful (R := CommRingCat.of R)).homEquiv.symm.trans
    ((opEquiv _ _).trans
      { toFun := fun f => LocalizationChartParameters.grassmannOverlapAlgHomEquiv R τ A f.hom
        invFun := fun c => CommAlgCat.ofHom ((LocalizationChartParameters.grassmannOverlapAlgHomEquiv R τ A).symm c)
        left_inv := fun f => by
          apply CommAlgCat.hom_ext
          exact (LocalizationChartParameters.grassmannOverlapAlgHomEquiv R τ A).symm_apply_apply f.hom
        right_inv := fun c => (LocalizationChartParameters.grassmannOverlapAlgHomEquiv R τ A).apply_symm_apply c })

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Grassmann.OverlapSchemes
