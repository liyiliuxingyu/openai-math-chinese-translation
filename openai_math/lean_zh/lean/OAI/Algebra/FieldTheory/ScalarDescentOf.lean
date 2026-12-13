import OAI.AlgebraicGeometry.ComplexMultiplication.EmbeddingCoefficientField
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 有条件的标量下降 -/

namespace OAI.Algebra.FieldTheory.ScalarDescentOf

noncomputable section

/-!
# ScalarDescent 在 TracePairing 假设下的标量迹下降

假设 `hTracePairing` 是将给定的 TracePairing 命题特化到
有限 Galois 系数扩张 `K / ℚ` 的结果。利用它构造用于重建的迹对偶
基，未导入或调用任何仅有陈述的占位声明。
有理向量空间 `V` 表示张量或映射，`Hpq` 是指定的
复 Hodge 子空间。无须假设整个 `Hpq` 的稳定性、
`V` 的有限维性，也无须其他实质性前提。
-/

open scoped TensorProduct
open OAI.AlgebraicGeometry.ComplexMultiplication.EmbeddingCoefficientField.CM

/-- 利用 TracePairing 给出的对偶基重建张量。 -/
theorem trace_reconstruction_of_TracePairing
    (K V : Type*) [Field K] [Algebra ℚ K]
    [FiniteDimensional ℚ K] [AddCommGroup V] [Module ℚ V]
    (hTracePairing : (Algebra.traceForm ℚ K).Nondegenerate)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℚ K) (t : K ⊗[ℚ] V) :
    ∑ i, ((Algebra.traceForm ℚ K).dualBasis hTracePairing b) i ⊗ₜ[ℚ]
      AlgebraicGeometry.ComplexMultiplication.ScalarDescent.CM.scalarTrace ℚ K V (b i • t) = t := by
  induction t using TensorProduct.inductionOn with
  | tmul a v =>
    simp only [TensorProduct.smul_tmul', smul_eq_mul, AlgebraicGeometry.ComplexMultiplication.ScalarDescent.CM.scalarTrace_tmul]
    calc
      ∑ i, ((Algebra.traceForm ℚ K).dualBasis hTracePairing b) i ⊗ₜ[ℚ]
          (Algebra.trace ℚ K (b i * a) • v) =
          (∑ i, ((Algebra.traceForm ℚ K).dualBasis hTracePairing b).repr a i •
            ((Algebra.traceForm ℚ K).dualBasis hTracePairing b) i) ⊗ₜ[ℚ] v := by
        rw [TensorProduct.sum_tmul]
        apply Finset.sum_congr rfl
        intro i _
        rw [(Algebra.traceForm ℚ K).dualBasis_repr_apply,
          Algebra.traceForm_apply, mul_comm a (b i), TensorProduct.smul_tmul]
      _ = a ⊗ₜ[ℚ] v := by rw [Module.Basis.sum_repr]
  | add x y hx hy =>
    simp only [smul_add, map_add, TensorProduct.tmul_add,
      Finset.sum_add_distrib, hx, hy]

/-- ScalarDescent 将给定的迹配对非退化性作为显式前提。 -/
theorem scalar_trace_descent
    (K : IntermediateField ℚ ℂ)
    [FiniteDimensional ℚ K] [IsGalois ℚ K]
    (V : Type*) [AddCommGroup V] [Module ℚ V]
    (Hpq : Submodule ℂ (AlgebraicGeometry.ComplexMultiplication.WeightOne.CM.Complexification V))
    (t : K ⊗[ℚ] V)
    (hconj : ∀ σ : K ≃ₐ[ℚ] K,
      AlgebraicGeometry.ComplexMultiplication.EmbeddingCoefficientField.CM.coefficientInclusion K V (AlgebraicGeometry.ComplexMultiplication.ScalarDescent.CM.scalarConjugate ℚ K V σ t) ∈ Hpq)
    (hTracePairing : (Algebra.traceForm ℚ K).Nondegenerate) :
    t ∈ Submodule.span K
      {y : K ⊗[ℚ] V |
        ∃ v : V,
          y = (1 : K) ⊗ₜ[ℚ] v ∧
          (1 : ℂ) ⊗ₜ[ℚ] v ∈ Hpq} := by
  classical
  have htrace (a : K) :
      (1 : ℂ) ⊗ₜ[ℚ] AlgebraicGeometry.ComplexMultiplication.ScalarDescent.CM.scalarTrace ℚ K V (a • t) ∈ Hpq := by
    change AlgebraicGeometry.ComplexMultiplication.EmbeddingCoefficientField.CM.coefficientInclusion K V
      ((1 : K) ⊗ₜ[ℚ] AlgebraicGeometry.ComplexMultiplication.ScalarDescent.CM.scalarTrace ℚ K V (a • t)) ∈ Hpq
    rw [AlgebraicGeometry.ComplexMultiplication.ScalarDescent.CM.scalarTrace_eq_sum_conjugates, map_sum]
    apply Hpq.sum_mem
    intro σ _
    rw [AlgebraicGeometry.ComplexMultiplication.ScalarDescent.CM.scalarConjugate_smul, AlgebraicGeometry.ComplexMultiplication.EmbeddingCoefficientField.CM.coefficientInclusion_smul]
    exact Hpq.smul_mem _ (hconj σ)
  let b := Module.finBasis ℚ K
  rw [← trace_reconstruction_of_TracePairing K V hTracePairing b t]
  apply Submodule.sum_mem
  intro i _
  have hmem : (1 : K) ⊗ₜ[ℚ] AlgebraicGeometry.ComplexMultiplication.ScalarDescent.CM.scalarTrace ℚ K V (b i • t) ∈
      Submodule.span K
        {y : K ⊗[ℚ] V |
          ∃ v : V, y = (1 : K) ⊗ₜ[ℚ] v ∧ (1 : ℂ) ⊗ₜ[ℚ] v ∈ Hpq} :=
    Submodule.subset_span ⟨_, rfl, htrace (b i)⟩
  simpa only [TensorProduct.smul_tmul', smul_eq_mul, mul_one] using
    Submodule.smul_mem _ (((Algebra.traceForm ℚ K).dualBasis hTracePairing b) i) hmem

end

end OAI.Algebra.FieldTheory.ScalarDescentOf
