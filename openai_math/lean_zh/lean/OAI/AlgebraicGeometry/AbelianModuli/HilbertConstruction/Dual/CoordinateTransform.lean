import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LSum
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 坐标变换 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Dual.CoordinateTransform

noncomputable section

/-! 点坐标作线性变换时，截面系数相应地按反变方式变换。
射影坐标作用采用哪一种转置约定，
由实际的对偶配对确定。 -/
universe u v
variable {R : Type u} [CommRing R] {ι : Type v} [Fintype ι]

def pointCoordinateDualTransform (T : (ι → R) ≃ₗ[R] (ι → R)) :
    Module.Dual R (ι →₀ R) ≃ₗ[R] Module.Dual R (ι →₀ R) :=
  (Finsupp.llift R R R ι).symm.trans (T.trans (Finsupp.llift R R R ι))

def pointCoordinateCoefficientTransform (T : (ι → R) ≃ₗ[R] (ι → R)) :
    (ι →₀ R) ≃ₗ[R] (ι →₀ R) :=
  (Module.evalEquiv R (ι →₀ R)).trans
    ((pointCoordinateDualTransform T).dualMap.trans (Module.evalEquiv R (ι →₀ R)).symm)

theorem pointCoordinateCoefficientTransform_pairing
    (T : (ι → R) ≃ₗ[R] (ι → R)) (φ : Module.Dual R (ι →₀ R)) (a : ι →₀ R) :
    φ (pointCoordinateCoefficientTransform T a) = pointCoordinateDualTransform T φ a := by
  change φ ((Module.evalEquiv R (ι →₀ R)).symm
    ((pointCoordinateDualTransform T).dualMap (Module.evalEquiv R (ι →₀ R) a))) = _
  rw [Module.apply_evalEquiv_symm_apply]
  rfl

theorem pointCoordinateCoefficientTransform_values
    (T : (ι → R) ≃ₗ[R] (ι → R)) (v : ι → R) (i : ι) :
    (Finsupp.llift R R R ι v)
      (pointCoordinateCoefficientTransform T (Finsupp.single i 1)) = T v i := by
  rw [pointCoordinateCoefficientTransform_pairing]
  change (Finsupp.llift R R R ι
    (T ((Finsupp.llift R R R ι).symm (Finsupp.llift R R R ι v)))) (Finsupp.single i 1) = _
  rw [LinearEquiv.symm_apply_apply]
  exact congrFun ((Finsupp.llift R R R ι).symm_apply_apply (T v)) i

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Dual.CoordinateTransform
