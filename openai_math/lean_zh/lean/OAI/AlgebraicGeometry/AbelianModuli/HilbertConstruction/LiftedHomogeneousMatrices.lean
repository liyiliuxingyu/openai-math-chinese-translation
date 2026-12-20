import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Homogeneous.QuotientParameters
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Homogeneous.MultiplicationMatrices
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 提升后的齐次矩阵 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LiftedHomogeneousMatrices

noncomputable section

/-!
整体齐次商参数概形所用的、以提升后的单项式指标类型
为行列指标的乘法矩阵。提升指标保持线性映射
以及系数的自然性。
-/

universe u v

variable (R : Type (max u v)) [CommRing R] (σ : Type v) [Finite σ] (d : ℕ)

def liftedHomogeneousMultiplicationMatrix (i : σ) :
    Matrix (ULift.{u} (Homogeneous.Coordinates.HomogeneousMonomials σ (d + 1))) (ULift.{u} (Homogeneous.Coordinates.HomogeneousMonomials σ d)) R :=
  (Homogeneous.MultiplicationMatrices.homogeneousMultiplicationMatrix R σ d i).submatrix ULift.down ULift.down

omit [Finite σ] in
theorem liftedHomogeneousMultiplicationMatrix_map {A : Type (max u v)} [CommRing A]
    (φ : R →+* A) (i : σ) :
    (liftedHomogeneousMultiplicationMatrix R σ d i).map φ =
      liftedHomogeneousMultiplicationMatrix A σ d i := by
  change ((Homogeneous.MultiplicationMatrices.homogeneousMultiplicationMatrix R σ d i).map φ).submatrix ULift.down ULift.down = _
  rw [Homogeneous.MultiplicationMatrices.homogeneousMultiplicationMatrix_map]
  rfl

theorem liftedHomogeneousMultiplicationMatrix_represents (i : σ)
    (p : MvPolynomial.homogeneousSubmodule σ R d) :
    Matrix.toLin' (liftedHomogeneousMultiplicationMatrix R σ d i)
        (Homogeneous.QuotientParameters.homogeneousLiftedCoordinates σ d R p) =
      Homogeneous.QuotientParameters.homogeneousLiftedCoordinates σ (d + 1) R (Homogeneous.MultiplicationMatrices.homogeneousMultiplyX R σ d i p) := by
  change Matrix.toLin' ((Homogeneous.MultiplicationMatrices.homogeneousMultiplicationMatrix R σ d i).submatrix ULift.down
      (Equiv.ulift : ULift.{u} (Homogeneous.Coordinates.HomogeneousMonomials σ d) ≃ Homogeneous.Coordinates.HomogeneousMonomials σ d)) _ = _
  rw [Matrix.toLin'_submatrix]
  change (fun b : ULift.{u} (Homogeneous.Coordinates.HomogeneousMonomials σ (d + 1)) =>
    Matrix.toLin' (Homogeneous.MultiplicationMatrices.homogeneousMultiplicationMatrix R σ d i) (Homogeneous.Coordinates.homogeneousCoordinates R σ d p) b.down) =
      (fun b => Homogeneous.Coordinates.homogeneousCoordinates R σ (d + 1) (Homogeneous.MultiplicationMatrices.homogeneousMultiplyX R σ d i p) b.down)
  rw [Homogeneous.MultiplicationMatrices.homogeneousMultiplicationMatrix_represents]

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LiftedHomogeneousMatrices
