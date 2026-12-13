import OAI.Algebra.DepthFive.Basic
import OAI.Algebra.DepthFive.MatrixPaths
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

noncomputable section
open scoped BigOperators

namespace Problem335

variable {σ ι R : Type*}

/-- 在任意映射下，将列表替换为通过有限指标给出的枚举。 -/
theorem map_finRange_get_eq {α β : Type*} (xs : List α) (f : α → β) :
    ((List.finRange xs.length).map (fun k => f (xs.get k))) = xs.map f := by
  simpa only [List.map_map, Function.comp_def] using
    congrArg (List.map f) (List.map_get_finRange xs)

/-- 用电路输入列表所用的有限指标形式表示矩阵路径展开。 -/
theorem matrixEntryPaths_get_sum_prod [Fintype ι] [DecidableEq ι] [Semiring R]
    (A : σ → Matrix ι ι R) (labels : List σ) (i j : ι) :
    ((List.finRange (matrixEntryPaths labels i j).length).map
      (fun k => (((matrixEntryPaths labels i j).get k).map
        (fun e => A e.1 e.2.1 e.2.2)).prod)).sum =
      ((labels.map A).prod) i j := by
  rw [map_finRange_get_eq (matrixEntryPaths labels i j)
    (fun p : List (σ × ι × ι) => (p.map (fun e => A e.1 e.2.1 e.2.2)).prod)]
  exact matrixEntryPaths_sum_prod A labels i j

/-- 将同一展开写成有限和，便于构造以有限类型为指标的门。 -/
theorem matrixEntryPaths_fin_sum_prod [Fintype ι] [DecidableEq ι] [Semiring R]
    (A : σ → Matrix ι ι R) (labels : List σ) (i j : ι) :
    (∑ k : Fin (matrixEntryPaths labels i j).length,
      (((matrixEntryPaths labels i j).get k).map
        (fun e => A e.1 e.2.1 e.2.2)).prod) =
      ((labels.map A).prod) i j := by
  rw [← List.sum_ofFn]
  have h := congrArg
    (List.map (fun p : List (σ × ι × ι) => (p.map (fun e => A e.1 e.2.1 e.2.2)).prod))
    (List.ofFn_get (matrixEntryPaths labels i j))
  simp only [List.map_ofFn, Function.comp_def] at h
  rw [h]
  exact matrixEntryPaths_sum_prod A labels i j

/-- 每条由有限指标指定的路径都恰好贡献一次其标号所声明的次数。 -/
theorem matrixEntryPaths_get_weight_sum [Fintype ι] [DecidableEq ι]
    (labels : List σ) (i j : ι) (w : σ → ℕ)
    (k : Fin (matrixEntryPaths labels i j).length) :
    ((((matrixEntryPaths labels i j).get k).map (fun e => w e.1)).sum) =
      (labels.map w).sum := by
  have h := matrixEntryPaths_labels labels i j _ (List.get_mem _ k)
  have hm := congrArg (List.map w) h
  simpa only [List.map_map, Function.comp_def] using congrArg List.sum hm

/-- 每个对应于分块乘积某一矩阵元素的中层门，恰好对该矩阵乘积中相应的变量单项式求和。 -/
theorem matrixEntryPaths_get_sum_monomial (K : Type*) [CommSemiring K] (n : ℕ)
    (labels : List (Fin n)) (i j : Fin n) :
    ((List.finRange (matrixEntryPaths labels i j).length).map
      (fun k => (((matrixEntryPaths labels i j).get k).map
        (fun e => (MvPolynomial.X e : MvPolynomial (Fin n × Fin n × Fin n) K))).prod)).sum =
      ((labels.map (immLayer K n)).prod) i j := by
  exact matrixEntryPaths_get_sum_prod (immLayer K n) labels i j

end Problem335

end

end OAI
