import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LiftedHomogeneousMatrices
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.GradedQuotientFamilies
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 提升后的商的关联条件 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 实际的齐次商关系满足由提升后的参数概形矩阵给出的条件。 -/

universe u v

variable (R : Type (max u v)) [CommRing R] (σ : Type v) [Finite σ] (d : ℕ)

theorem LiftedQuotientIncidence.liftedHomogeneous_incidence_iff (i : σ)
    (N : Submodule R (MvPolynomial.homogeneousSubmodule σ R d))
    (K : Submodule R (MvPolynomial.homogeneousSubmodule σ R (d + 1))) :
    N.map (Homogeneous.QuotientParameters.homogeneousLiftedCoordinates.{u, v} σ d R).toLinearMap ≤
      (K.map (Homogeneous.QuotientParameters.homogeneousLiftedCoordinates.{u, v} σ (d + 1) R).toLinearMap).comap
        (Matrix.toLin' (LiftedHomogeneousMatrices.liftedHomogeneousMultiplicationMatrix.{u, v} R σ d i)) ↔
          N ≤ K.comap (Homogeneous.MultiplicationMatrices.homogeneousMultiplyX R σ d i) :=
  Homogeneous.IdealIncidence.coordinate_submodule_incidence_iff (Homogeneous.QuotientParameters.homogeneousLiftedCoordinates σ d R)
    (Homogeneous.QuotientParameters.homogeneousLiftedCoordinates σ (d + 1) R) (Homogeneous.MultiplicationMatrices.homogeneousMultiplyX R σ d i)
    (Matrix.toLin' (LiftedHomogeneousMatrices.liftedHomogeneousMultiplicationMatrix R σ d i))
    (LiftedHomogeneousMatrices.liftedHomogeneousMultiplicationMatrix_represents R σ d i) N K

theorem GradedQuotientFamilies.GradedQuotientData.lifted_incidence {r : ℕ → ℕ}
    (D : GradedQuotientFamilies.GradedQuotientData R σ r) (i : σ) :
    (D.quotient d).toSubmodule.map (Homogeneous.QuotientParameters.homogeneousLiftedCoordinates.{u, v} σ d R).toLinearMap ≤
      ((D.quotient (d + 1)).toSubmodule.map
        (Homogeneous.QuotientParameters.homogeneousLiftedCoordinates.{u, v} σ (d + 1) R).toLinearMap).comap
          (Matrix.toLin' (LiftedHomogeneousMatrices.liftedHomogeneousMultiplicationMatrix.{u, v} R σ d i)) :=
  (LiftedQuotientIncidence.liftedHomogeneous_incidence_iff R σ d i _ _).mpr (D.variable_mul d i)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
