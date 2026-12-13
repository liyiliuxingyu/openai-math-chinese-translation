import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
/-!
# 阶乘提升的一个有限反例

十个标号中，第一个单元格的行标号为 0、1、2，列标号为 3、4、5，
第二个单元格的行标号为 6、7，列标号为 8、9。固定前
三行作条件化，得到的添加矩阵是对称矩阵，且有两个互异的
正特征值。这个有限反例并未形式化
列联表的随机化近似算法。
-/
noncomputable section

namespace DistinctLifts

abbrev Label := Fin 10
abbrev Remaining := Fin 7

def count (S : Finset Label) (lo hi : ℕ) : ℕ :=
  (S.filter fun i => lo ≤ i.val ∧ i.val < hi).card
/-- 容量为 3 和 2、权重恒为一时的阶乘提升。
这里先在所有集合上定义，再限制到 5 元子集上。 -/
def factorialLift (S : Finset Label) : ℝ :=
  ((count S 0 3).factorial : ℝ) * (count S 3 6).factorial / (3 : ℕ).factorial *
    (((count S 6 8).factorial : ℝ) * (count S 8 10).factorial / (2 : ℕ).factorial)

def fixed : Finset Label := {0, 1, 2}
def remaining (i : Remaining) : Label := ⟨i.val + 3, by exact Nat.add_lt_add_right i.isLt 3⟩
def conditioned (i j : Remaining) : Finset Label := fixed ∪ {remaining i, remaining j}

theorem conditioned_card (i j : Remaining) (h : i ≠ j) :
    (conditioned i j).card = 5 := by
  exact (by decide : ∀ i j : Remaining, i ≠ j → (conditioned i j).card = 5) i j h

/-- 由行条件化实际得到的添加矩阵，其对角元按要求全为零。 -/
def additionMatrix : Matrix Remaining Remaining ℝ :=
  fun i j => if i = j then 0 else factorialLift (conditioned i j)
/-- 第一块对应第一个单元格的三列。第二块对应第二个单元格的两行及
两列，其中同类标号对与异类标号对所对应的矩阵元不同。 -/
def explicitMatrix : Matrix Remaining Remaining ℝ := fun i j =>
  if i = j then 0 else
  if (i.val < 3 ∧ j.val < 3) ∨
    (3 ≤ i.val ∧ i.val < 5 ∧ 3 ≤ j.val ∧ j.val < 5) ∨
    (5 ≤ i.val ∧ 5 ≤ j.val) then 1 else 1 / 2

theorem additionMatrix_eq : additionMatrix = explicitMatrix := by
  have hcard : ({0, 1, 2} : Finset Label).card = 3 := by decide
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [additionMatrix, explicitMatrix, factorialLift, count,
      conditioned, fixed, remaining, Finset.filter_insert, Finset.filter_singleton,
      Finset.card_insert_of_notMem, Nat.factorial_succ, hcard]

theorem additionMatrix_symmetric : Matrix.IsSymm additionMatrix := by
  rw [additionMatrix_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [explicitMatrix, Matrix.transpose_apply]

/-- 两种符号取法下，前三个坐标都非零且对应相等。 -/
def eigenvector (s : ℝ) : Remaining → ℝ := fun i => if i.val < 3 then 2 else s

theorem eigenvector_nonzero (s : ℝ) : eigenvector s ≠ 0 := by
  intro h
  have := congrFun h (0 : Remaining)
  norm_num [eigenvector] at this

/-- 计算中分别保留第二块的全部四个分量。 -/
theorem eigenvector_equation (s : ℝ) (hs : s ^ 2 = 3) :
    additionMatrix.mulVecLin (eigenvector s) = (2 + s) • eigenvector s := by
  rw [additionMatrix_eq]
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      explicitMatrix, eigenvector] <;> nlinarith

theorem eigenvalue_of_square (s : ℝ) (hs : s ^ 2 = 3) :
    Module.End.HasEigenvalue additionMatrix.mulVecLin (2 + s) := by
  apply Module.End.hasEigenvalue_of_hasEigenvector
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
  exact ⟨eigenvector_equation s hs, eigenvector_nonzero s⟩
/-- 按重数计仍至多有一个正特征值的必要条件。
按原生定义得到的两个互异正特征值已足以与该条件矛盾，
因而无须对惯性指数采用任何约定。 -/
def PositiveEigenvaluesUnique (A : Matrix Remaining Remaining ℝ) : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b →
    Module.End.HasEigenvalue A.mulVecLin a → Module.End.HasEigenvalue A.mulVecLin b → a = b

theorem two_distinct_positive_eigenvalues :
    0 < 2 + Real.sqrt 3 ∧ 0 < 2 - Real.sqrt 3 ∧
    2 + Real.sqrt 3 ≠ 2 - Real.sqrt 3 ∧
    Module.End.HasEigenvalue additionMatrix.mulVecLin (2 + Real.sqrt 3) ∧
    Module.End.HasEigenvalue additionMatrix.mulVecLin (2 - Real.sqrt 3) := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hn := Real.sqrt_nonneg (3 : ℝ)
  have hp : 0 < Real.sqrt (3 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  refine ⟨by positivity, by nlinarith, by nlinarith, eigenvalue_of_square _ hs, ?_⟩
  have hm : (-Real.sqrt (3 : ℝ)) ^ 2 = 3 := by nlinarith
  simpa only [sub_eq_add_neg] using eigenvalue_of_square _ hm
/-- 条件化所得的阶乘提升不满足添加性质所要求的谱必要条件。
这里对另一种提升不作断言。 -/
theorem factorial_lift_fails_addition_signature :
    ¬ PositiveEigenvaluesUnique additionMatrix := by
  obtain ⟨hp, hm, hne, hep, hem⟩ := two_distinct_positive_eigenvalues
  intro h
  exact hne (h _ _ hp hm hep hem)

/-- 剩余标号分为三个一组和四个一组，向量的坐标在各组内分别为常数。 -/
def blockVector (a b : ℝ) : Remaining → ℝ := fun i => if i.val < 3 then a else b

theorem restricted_quadratic (a b : ℝ) :
    dotProduct (blockVector a b) (additionMatrix.mulVec (blockVector a b)) =
      6 * a ^ 2 + 12 * a * b + 8 * b ^ 2 := by
  rw [additionMatrix_eq]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, explicitMatrix, blockVector]
  ring
/-- 完整的有限反例。条件化后的集合具有所需的基数，
实际得到的阶乘提升矩阵具有对称性，并且按原生线性映射接口
中的定义，它有两个互异的正特征值。 -/
theorem factorial_lift_counterexample :
    (∀ i j : Remaining, i ≠ j → (conditioned i j).card = 5) ∧
    Matrix.IsSymm additionMatrix ∧
    0 < 2 + Real.sqrt 3 ∧ 0 < 2 - Real.sqrt 3 ∧
    2 + Real.sqrt 3 ≠ 2 - Real.sqrt 3 ∧
    Module.End.HasEigenvalue additionMatrix.mulVecLin (2 + Real.sqrt 3) ∧
    Module.End.HasEigenvalue additionMatrix.mulVecLin (2 - Real.sqrt 3) := by
  exact ⟨conditioned_card, additionMatrix_symmetric, two_distinct_positive_eigenvalues⟩

end DistinctLifts

end

end OAI
