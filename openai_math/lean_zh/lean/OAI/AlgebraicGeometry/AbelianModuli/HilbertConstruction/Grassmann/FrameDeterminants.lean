import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Grassmann.PolynomialCoordinates
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 标架行列式 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 在 Grassmann 商坐标图中更换标架的行列式判据。 -/

universe u v

variable {R : Type u} [CommRing R] {V : Type v} [AddCommGroup V] [Module R V] {k : ℕ}

/-- 在任意交换环上，方阵给出的映射为双射当且仅当其行列式是单位。 -/
theorem Grassmann.FrameDeterminants.matrix_bijective_iff_isUnit_det (M : Matrix (Fin k) (Fin k) R) :
    Function.Bijective M.mulVec ↔ IsUnit M.det := by
  constructor
  · intro h
    exact M.isUnit_iff_isUnit_det.mp (Matrix.mulVec_surjective_iff_isUnit.mp h.surjective)
  · intro h
    have hu := M.isUnit_iff_isUnit_det.mpr h
    exact ⟨Matrix.mulVec_injective_of_isUnit hu, Matrix.mulVec_surjective_iff_isUnit.mpr hu⟩

/-- 用商的已有标架表示候选新标架所得的矩阵。 -/
def Quotient.Charts.QuotientChart.frameMatrix (c : Quotient.Charts.QuotientChart R (Fin k → R) V)
    (a : (Fin k → R) →ₗ[R] ((Fin k → R) × V)) : Matrix (Fin k) (Fin k) R :=
  LinearMap.toMatrix' (c.frame.symm.toLinearMap.comp (c.val.mkQ.comp a))

/-- 标架矩阵等于第一分量与第二分量的坐标像之和。 -/
theorem Quotient.Charts.QuotientChart.frameMatrix_mulVec (c : Quotient.Charts.QuotientChart R (Fin k → R) V)
    (a : (Fin k → R) →ₗ[R] ((Fin k → R) × V)) (x : Fin k → R) :
    (c.frameMatrix a).mulVec x = (a x).1 + c.coordinates (a x).2 := by
  have he : (c.frameMatrix a).mulVecLin = c.frame.symm.toLinearMap.comp (c.val.mkQ.comp a) :=
    LinearMap.toMatrix'.symm_apply_apply _
  exact (LinearMap.congr_fun he x).trans (c.frame_symm_mkQ (a x).1 (a x).2)

/-- 候选新标架恰在行列式可逆的轨迹上构成商的一组基。 -/
theorem Quotient.Charts.QuotientChart.frame_bijective_iff_isUnit_det (c : Quotient.Charts.QuotientChart R (Fin k → R) V)
    (a : (Fin k → R) →ₗ[R] ((Fin k → R) × V)) :
    Function.Bijective (c.val.mkQ.comp a) ↔ IsUnit (c.frameMatrix a).det := by
  have he : (c.frameMatrix a).mulVecLin = c.frame.symm.toLinearMap.comp (c.val.mkQ.comp a) :=
    LinearMap.toMatrix'.symm_apply_apply _
  have hbij : Function.Bijective (c.frameMatrix a).mulVec ↔
      Function.Bijective (c.val.mkQ.comp a) := by
    change Function.Bijective ((c.frameMatrix a).mulVecLin) ↔ _
    rw [he]
    exact EquivLike.comp_bijective (c.val.mkQ.comp a) c.frame.symm
  exact hbij.symm.trans (Grassmann.FrameDeterminants.matrix_bijective_iff_isUnit_det _)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
