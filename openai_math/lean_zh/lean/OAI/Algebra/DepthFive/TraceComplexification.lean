import OAI.Algebra.DepthFive.TraceExpansion
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

/-! 实的非负路径矩阵可视为复矩阵，
其两个迹矩均保持不变。 -/

noncomputable section
open scoped BigOperators Matrix

namespace Problem335

variable {I J P : Type*} [Fintype I] [Fintype J] [Fintype P]
  [DecidableEq I] [DecidableEq J]

/-- 逐项复化将实 Gram 矩阵送至复 Gram 矩阵。 -/
theorem complexify_gram {I : Type u_1} {J : Type u_2}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] (A : Matrix J I ℝ) :
    (A.map Complex.ofReal).conjTranspose * A.map Complex.ofReal =
      (A.transpose * A).map Complex.ofReal := by
  ext i k
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply,
    Complex.ofReal_sum, Complex.ofReal_mul]

/-- 逐项复化保持迹的实部不变。 -/
theorem trace_complexify_re {I : Type u_1} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) :
    (A.map Complex.ofReal).trace.re = A.trace := by
  simp [Matrix.trace, Matrix.map_apply]

/-- 实系数域与复系数域上的一阶矩相同。 -/
theorem complexify_first_trace (A : Matrix J I ℝ) :
    ((A.map Complex.ofReal).conjTranspose * A.map Complex.ofReal).trace.re =
      (A.transpose * A).trace := by
  rw [complexify_gram, trace_complexify_re]

/-- 实系数域与复系数域上的二阶矩相同。 -/
theorem complexify_second_trace (A : Matrix J I ℝ) :
    (((A.map Complex.ofReal).conjTranspose * A.map Complex.ofReal) ^ 2).trace.re =
      ((A.transpose * A) ^ 2).trace := by
  rw [complexify_gram]
  have h : ((A.transpose * A).map Complex.ofReal) ^ 2 =
      ((A.transpose * A) ^ 2).map Complex.ofReal := by
    exact (Matrix.map_pow (A.transpose * A) Complex.ofRealHom 2).symm
  rw [h, trace_complexify_re]

/-- 对路径矩阵作复化，只需将其权重复化。 -/
theorem pathShiftMatrix_complexify {I : Type u_1} {J : Type u_2} {P : Type u_3}
    [Fintype I] [Fintype J] [Fintype P] [DecidableEq I] [DecidableEq J]
    (shift : I → P → J) (weight : I → P → ℝ) :
    (pathShiftMatrix shift weight).map Complex.ofReal =
      pathShiftMatrix shift (fun i p => (weight i p : ℂ)) := by
  ext j i
  simp only [pathShiftMatrix, Matrix.map_apply, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro p hp
  split_ifs <;> simp

/-- 以质量的平方根为权重的路径矩阵的第一个复迹。 -/
theorem complex_path_first_trace_sqrt
    (shift : I → P → J) (mass : I → P → ℝ)
    (hnonneg : ∀ i p, 0 ≤ mass i p)
    (hdisjoint : ∀ i p q, p ≠ q → shift i p = shift i q →
      mass i p = 0 ∨ mass i q = 0) :
    let A := pathShiftMatrix shift (fun i p => (Real.sqrt (mass i p) : ℂ))
    (A.conjTranspose * A).trace.re = ∑ i, ∑ p, mass i p := by
  dsimp
  rw [← pathShiftMatrix_complexify, complexify_first_trace]
  exact pathShiftMatrix_first_trace_sqrt shift mass hnonneg hdisjoint

/-- 路径权重为实数时，第二个复迹的四路径表达式。 -/
theorem complex_path_second_trace_four_paths
    (shift : I → P → J) (weight : I → P → ℝ) :
    let A := pathShiftMatrix shift (fun i p => (weight i p : ℂ))
    ((A.conjTranspose * A) ^ 2).trace.re =
      ∑ i, ∑ k, ∑ p, ∑ q, ∑ r, ∑ s,
        if shift i p = shift k q ∧ shift i r = shift k s then
          weight i p * weight k q * weight i r * weight k s else 0 := by
  dsimp
  rw [← pathShiftMatrix_complexify, complexify_second_trace]
  exact pathShiftMatrix_second_trace_four_paths shift weight

end Problem335

end

end OAI
