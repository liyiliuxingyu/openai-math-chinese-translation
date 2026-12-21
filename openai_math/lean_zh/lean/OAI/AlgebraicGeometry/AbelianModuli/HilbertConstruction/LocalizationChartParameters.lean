import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Chart.OverlapDeterminants
import Mathlib.RingTheory.Localization.Away.Basic
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 局部化坐标卡的参数 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LocalizationChartParameters

noncomputable section

/-! 将坐标卡的坐标代数局部化，所施加的恰好是交叠行列式条件。 -/

universe u v w

/-- 以主局部化为定义域的代数映射对应于使其分母可逆的映射。 -/
def localizationAwayAlgHomEquiv {R : Type u} {P : Type v} {A : Type w}
    [CommRing R] [CommRing P] [CommRing A] [Algebra R P] [Algebra R A] (d : P) :
    (Localization.Away d →ₐ[R] A) ≃ {φ : P →ₐ[R] A // IsUnit (φ d)} where
  toFun f := ⟨f.comp (Algebra.algHom R P (Localization.Away d)),
    (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away d) d).map f⟩
  invFun φ := IsLocalization.Away.liftAlgHom d φ.property
  left_inv f := by
    apply IsLocalization.algHom_ext (Submonoid.powers d)
    ext p
    exact IsLocalization.Away.lift_eq d
      ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away d) d).map f) p
  right_inv φ := by
    apply Subtype.ext
    ext p
    exact IsLocalization.Away.lift_eq d φ.property p

variable (R : Type u) [CommRing R] {k l : ℕ} (τ : Equiv.Perm (Fin k ⊕ Fin l))

/-- 既落在标准坐标卡内又落在由坐标置换选出的坐标卡内的点。 -/
def GrassmannOverlapPoint (A : Type v) [CommRing A] :=
  {c : Grassmann.Charts.GrassmannChart A (Fin l → A) k //
    Function.Bijective ((Grassmann.Charts.grassmannQuotientChartEquiv c).firstBlock
      (Chart.CoordinatePermutations.chartCoordinatePermutation A τ).toLinearMap)}

/-- 多项式坐标双射恰好限制到行列式可逆这一条件上。 -/
def grassmannOverlapPolynomialEquiv (A : Type v) [CommRing A] [Algebra R A] :
    {φ : MvPolynomial (Fin k × Fin l) R →ₐ[R] A // IsUnit (φ (Chart.OverlapDeterminants.chartOverlapPolynomial R τ))} ≃
      GrassmannOverlapPoint τ A where
  toFun φ := ⟨Grassmann.PolynomialCoordinates.grassmannChartPolynomialEquiv φ.val,
    (Chart.OverlapDeterminants.chartOverlapPolynomial_isUnit_iff φ.val τ).mp φ.property⟩
  invFun c := ⟨Grassmann.PolynomialCoordinates.grassmannChartPolynomialEquiv.symm c.val,
    (Chart.OverlapDeterminants.chartOverlapPolynomial_isUnit_iff (Grassmann.PolynomialCoordinates.grassmannChartPolynomialEquiv.symm c.val) τ).mpr
      (by simpa only [Equiv.apply_symm_apply] using c.property)⟩
  left_inv φ := Subtype.ext (Grassmann.PolynomialCoordinates.grassmannChartPolynomialEquiv.symm_apply_apply φ.val)
  right_inv c := Subtype.ext (Grassmann.PolynomialCoordinates.grassmannChartPolynomialEquiv.apply_symm_apply c.val)

/-- 局部化后的坐标代数恰好参数化交叠处的点。 -/
def grassmannOverlapAlgHomEquiv (A : Type v) [CommRing A] [Algebra R A] :
    (Localization.Away (Chart.OverlapDeterminants.chartOverlapPolynomial R τ) →ₐ[R] A) ≃ GrassmannOverlapPoint τ A :=
  (localizationAwayAlgHomEquiv (Chart.OverlapDeterminants.chartOverlapPolynomial R τ)).trans
    (grassmannOverlapPolynomialEquiv R τ A)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LocalizationChartParameters
