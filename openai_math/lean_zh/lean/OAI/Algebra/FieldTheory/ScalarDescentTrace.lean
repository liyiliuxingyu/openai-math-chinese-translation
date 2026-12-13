import OAI.Algebra.FieldTheory.ScalarDescentOf
import OAI.Algebra.FieldTheory.TracePairing
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 通过迹实现标量下降 -/

namespace OAI.Algebra.FieldTheory.ScalarDescentTrace.Core

/-!
# 无条件的 ScalarDescent

原有的条件定理仍可在 `ScalarDescent` 中使用。
对于有理向量空间 `V` 所在的任意类型宇宙，此入口定理的假设和结论
都与原命题完全相同。TracePairing 从有限 Galois 系数扩张推出
非退化性，因而无须预先给出任何待证的实质性结论。
-/

open scoped TensorProduct

/-- ScalarDescent 给出指定 Hodge 双次数的标量迹下降。 -/
theorem scalar_trace_descent
    (K : IntermediateField ℚ ℂ)
    [FiniteDimensional ℚ K] [IsGalois ℚ K]
    (V : Type*) [AddCommGroup V] [Module ℚ V]
    (Hpq : Submodule ℂ (AlgebraicGeometry.ComplexMultiplication.WeightOne.CM.Complexification V))
    (t : K ⊗[ℚ] V)
    (hconj : ∀ σ : K ≃ₐ[ℚ] K,
      AlgebraicGeometry.ComplexMultiplication.EmbeddingCoefficientField.CM.coefficientInclusion K V (AlgebraicGeometry.ComplexMultiplication.ScalarDescent.CM.scalarConjugate ℚ K V σ t) ∈ Hpq) :
    t ∈ Submodule.span K
      {y : K ⊗[ℚ] V |
        ∃ v : V,
          y = (1 : K) ⊗ₜ[ℚ] v ∧
          (1 : ℂ) ⊗ₜ[ℚ] v ∈ Hpq} := by
  exact ScalarDescentOf.scalar_trace_descent K V Hpq t hconj
    (TracePairing.HodgeTracePairing.trace_pairing_nondegenerate ℚ K)

end OAI.Algebra.FieldTheory.ScalarDescentTrace.Core
