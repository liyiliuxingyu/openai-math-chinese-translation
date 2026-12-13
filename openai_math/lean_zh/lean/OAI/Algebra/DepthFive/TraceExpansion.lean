import Mathlib
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

/-! IMM 论证中两个迹矩的有限矩阵展开。
这些恒等式不含任何解析或渐近假设。 -/

noncomputable section
open scoped BigOperators Matrix

namespace Problem335

variable {I J P R : Type*} [Fintype I] [Fintype J] [Fintype P]
  [DecidableEq I] [DecidableEq J]

/-- 每列均为路径平移的加权和的矩阵。 -/
def pathShiftMatrix [AddCommMonoid R] (shift : I → P → J) (weight : I → P → R) :
    Matrix J I R := by
  classical
  exact fun j i => ∑ p, if shift i p = j then weight i p else 0

/-- 展开实 Gram 矩阵得到各矩阵元的平方和。 -/
theorem trace_transpose_mul_self {I : Type u_1} {J : Type u_2}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] (A : Matrix J I ℝ) :
    Matrix.trace (A.transpose * A) = ∑ i, ∑ j, (A j i) ^ 2 := by
  simp [Matrix.trace, Matrix.mul_apply, pow_two]

/-- 二阶矩等于 Gram 矩阵所有元素的平方和。 -/
theorem trace_gram_sq {I : Type u_1} {J : Type u_2}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] (A : Matrix J I ℝ) :
    Matrix.trace ((A.transpose * A) ^ 2) =
      ∑ i, ∑ k, (∑ j, A j i * A j k) ^ 2 := by
  simp only [pow_two, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro k hk
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- Gram 矩阵元是对平移量相等的路径对作出的加权计数。 -/
theorem pathShiftMatrix_gram_apply
    {I : Type u_1} {J : Type u_2} {P : Type u_3} {R : Type u_4}
    [Fintype I] [Fintype J] [Fintype P] [DecidableEq I] [DecidableEq J] [CommSemiring R]
    (shift : I → P → J) (weight : I → P → R) (i k : I) :
    ((pathShiftMatrix shift weight).transpose * pathShiftMatrix shift weight) i k =
      ∑ p, ∑ q, if shift i p = shift k q then weight i p * weight k q else 0 := by
  classical
  simp only [Matrix.mul_apply, Matrix.transpose_apply, pathShiftMatrix]
  simp_rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q hq
  simp only [ite_mul, zero_mul, mul_ite, mul_zero]
  simp [eq_comm]

/-- 只需到达同一行的不同路径的权重乘积为零。
这样一来，若无效路径平移的权重为零，就可以为它指定
任意目标指标。 -/
theorem pathShiftMatrix_first_trace [CommSemiring R]
    (shift : I → P → J) (weight : I → P → R)
    (hdisjoint : ∀ i p q, p ≠ q → shift i p = shift i q →
      weight i p * weight i q = 0) :
    Matrix.trace ((pathShiftMatrix shift weight).transpose * pathShiftMatrix shift weight) =
      ∑ i, ∑ p, weight i p ^ 2 := by
  classical
  simp only [Matrix.trace, Matrix.diag_apply, pathShiftMatrix_gram_apply]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.sum_eq_single p]
  · simp [pow_two]
  · intro q hq hqp
    by_cases hs : shift i p = shift i q
    · simp [hs, hdisjoint i p q (Ne.symm hqp) hs]
    · simp [hs]
  · simp

/-- 路径平移在每一列上的单射性蕴含第一个迹恒等式。 -/
theorem pathShiftMatrix_first_trace_of_injective [CommSemiring R]
    (shift : I → P → J) (weight : I → P → R)
    (hinj : ∀ i, Function.Injective (shift i)) :
    Matrix.trace ((pathShiftMatrix shift weight).transpose * pathShiftMatrix shift weight) =
      ∑ i, ∑ p, weight i p ^ 2 := by
  apply pathShiftMatrix_first_trace
  intro i p q hpq hshift
  exact (hpq (hinj i hshift)).elim

/-- 第二个迹等于加权路径平移之间重叠量的平方和。 -/
theorem pathShiftMatrix_second_trace
    (shift : I → P → J) (weight : I → P → ℝ) :
    Matrix.trace (((pathShiftMatrix shift weight).transpose *
      pathShiftMatrix shift weight) ^ 2) =
      ∑ i, ∑ k, (∑ p, ∑ q,
        if shift i p = shift k q then weight i p * weight k q else 0) ^ 2 := by
  rw [trace_gram_sq]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro k hk
  congr 1
  exact pathShiftMatrix_gram_apply shift weight i k

/-- 复数域上使用实际伴随算子的 Frobenius 展开。 -/
theorem trace_conjTranspose_mul_self_complex {I : Type u_1} {J : Type u_2}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] (A : Matrix J I ℂ) :
    Matrix.trace (A.conjTranspose * A) =
      ∑ i, ∑ j, (Complex.normSq (A j i) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.normSq_eq_conj_mul_self]
  rfl

/-- 第二个迹矩的完整四路径展开。 -/
theorem pathShiftMatrix_second_trace_four_paths
    (shift : I → P → J) (weight : I → P → ℝ) :
    Matrix.trace (((pathShiftMatrix shift weight).transpose *
      pathShiftMatrix shift weight) ^ 2) =
      ∑ i, ∑ k, ∑ p, ∑ q, ∑ r, ∑ s,
        if shift i p = shift k q ∧ shift i r = shift k s then
          weight i p * weight k q * weight i r * weight k s else 0 := by
  rw [pathShiftMatrix_second_trace]
  simp only [pow_two]
  simp_rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.sum_congr rfl
  intro q hq
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro s hs
  by_cases h₁ : shift i p = shift k q <;>
    by_cases h₂ : shift i r = shift k s <;> simp [h₁, h₂, mul_assoc]

/-- 以质量的平方根为路径权重，即得到相应占用质量之和。
质量为零的无效路径无须具有不同的平移量。 -/
theorem pathShiftMatrix_first_trace_sqrt
    (shift : I → P → J) (mass : I → P → ℝ)
    (hnonneg : ∀ i p, 0 ≤ mass i p)
    (hdisjoint : ∀ i p q, p ≠ q → shift i p = shift i q →
      mass i p = 0 ∨ mass i q = 0) :
    Matrix.trace ((pathShiftMatrix shift (fun i p => Real.sqrt (mass i p))).transpose *
      pathShiftMatrix shift (fun i p => Real.sqrt (mass i p))) =
      ∑ i, ∑ p, mass i p := by
  rw [pathShiftMatrix_first_trace]
  · simp [Real.sq_sqrt, hnonneg]
  · intro i p q hpq hshift
    rcases hdisjoint i p q hpq hshift with h | h <;> simp [h]

end Problem335

end

end OAI
