import Mathlib
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

noncomputable section
open scoped BigOperators

namespace Problem335

variable {σ ι R : Type*}

/-- 经过非空矩阵层序列的所有带标号路径。
对于空序列，使用通常的单位矩阵路径约定。 -/
def matrixEntryPaths [Fintype ι] [DecidableEq ι] :
    List σ → ι → ι → List (List (σ × ι × ι))
  | [], i, j => if i = j then [[]] else []
  | [t], i, j => [[(t, i, j)]]
  | t :: u :: ts, i, j =>
      (Finset.univ.toList).flatMap fun k =>
        (matrixEntryPaths (u :: ts) k j).map fun p => (t, i, k) :: p

theorem list_sum_map_flatMap [AddMonoid R] {α β : Type*}
    (xs : List α) (f : α → List β) (g : β → R) :
    ((xs.flatMap f).map g).sum = (xs.map fun a => ((f a).map g).sum).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]

/-- 经过 `labels` 的路径在每一层恰好选取一个矩阵元素。 -/
theorem matrixEntryPaths_labels [Fintype ι] [DecidableEq ι]
    (labels : List σ) (i j : ι) (p : List (σ × ι × ι))
    (hp : p ∈ matrixEntryPaths labels i j) : p.map Prod.fst = labels := by
  induction labels generalizing i p with
  | nil =>
      by_cases hij : i = j <;> simp_all [matrixEntryPaths]
  | cons t ts ih =>
      cases ts with
      | nil => simp_all [matrixEntryPaths]
      | cons u us =>
          simp only [matrixEntryPaths, List.mem_flatMap, List.mem_map] at hp
          obtain ⟨k, _, q, hq, rfl⟩ := hp
          simp [ih k q hq]

/-- 每条枚举出的路径在每一层都有一条边。 -/
theorem matrixEntryPaths_path_length [Fintype ι] [DecidableEq ι]
    (labels : List σ) (i j : ι) (p : List (σ × ι × ι))
    (hp : p ∈ matrixEntryPaths labels i j) : p.length = labels.length := by
  have h := congrArg List.length (matrixEntryPaths_labels labels i j p hp)
  simpa using h

/-- 经过非空层列表的内部指标路径的数目。 -/
theorem matrixEntryPaths_length [Fintype ι] [DecidableEq ι]
    (labels : List σ) (hne : labels ≠ []) (i j : ι) :
    (matrixEntryPaths labels i j).length = Fintype.card ι ^ (labels.length - 1) := by
  induction labels generalizing i with
  | nil => exact (hne rfl).elim
  | cons t ts ih =>
      cases ts with
      | nil => simp [matrixEntryPaths]
      | cons u us =>
          simp only [matrixEntryPaths, List.length_flatMap, List.length_map]
          simp_rw [ih (by simp)]
          simp [pow_succ, Nat.mul_comm]

/-- 矩阵乘积由沿各条带标号路径所得的乘积求和给出。 -/
theorem matrixEntryPaths_sum_prod [Fintype ι] [DecidableEq ι] [Semiring R]
    (A : σ → Matrix ι ι R) (labels : List σ) (i j : ι) :
    ((matrixEntryPaths labels i j).map
      (fun p => (p.map (fun e => A e.1 e.2.1 e.2.2)).prod)).sum =
      ((labels.map A).prod) i j := by
  induction labels generalizing i with
  | nil => by_cases hij : i = j <;> simp [matrixEntryPaths, hij]
  | cons t ts ih =>
      cases ts with
      | nil => simp [matrixEntryPaths]
      | cons u us =>
          rw [matrixEntryPaths, list_sum_map_flatMap]
          simp only [List.map_map, Function.comp_def, List.map_cons, List.prod_cons]
          simp_rw [List.sum_map_mul_left, ih]
          simp [Finset.sum_map_toList, Matrix.mul_apply]

/-- 在有限和中，把有限元组拆为首坐标和余下的尾部。 -/
theorem sum_fin_succ_functions [Fintype ι] [AddCommMonoid R] {d : ℕ}
    (f : (Fin (d + 1) → ι) → R) :
    (∑ p, f p) = ∑ k : ι, ∑ p : Fin d → ι, f (Fin.cons k p) := by
  calc
    (∑ p, f p) = ∑ kp : ι × (Fin d → ι), f (Fin.cons kp.1 kp.2) :=
      (Equiv.sum_comp (Fin.consEquiv fun _ : Fin (d + 1) => ι) f).symm
    _ = _ := Fintype.sum_prod_type _

/-- 将矩阵乘积的一个元素按内部顶点的有限元组展开。 -/
theorem matrix_ofFn_prod_eq_sum_paths [Fintype ι] [DecidableEq ι] [Semiring R]
    (d : ℕ) (A : Fin (d + 1) → Matrix ι ι R) (i j : ι) :
    (List.ofFn A).prod i j =
      ∑ p : Fin d → ι,
        (List.ofFn fun t : Fin (d + 1) =>
          A t (Fin.cons (α := fun _ => ι) i p t) (Fin.snoc (α := fun _ => ι) p j t)).prod := by
  induction d generalizing i with
  | zero => simp [List.ofFn_succ, Fin.snoc_zero]
  | succ d ih =>
      rw [sum_fin_succ_functions]
      conv_lhs => rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro k hk
      rw [ih, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      conv_rhs => rw [List.ofFn_succ, List.prod_cons]
      simp only [← Fin.cons_snoc_eq_snoc_cons, Fin.cons_zero, Fin.cons_succ]

/-- 用有限列表指标选出的路径的标号。 -/
theorem matrixEntryPaths_get_labels [Fintype ι] [DecidableEq ι]
    (labels : List σ) (i j : ι) (p : Fin (matrixEntryPaths labels i j).length) :
    ((matrixEntryPaths labels i j).get p).map Prod.fst = labels :=
  matrixEntryPaths_labels labels i j _ (List.get_mem _ p)

/-- 每条由列表指标指定的路径的边数恰好等于列表的层数。 -/
theorem matrixEntryPaths_get_length [Fintype ι] [DecidableEq ι]
    (labels : List σ) (i j : ι) (p : Fin (matrixEntryPaths labels i j).length) :
    ((matrixEntryPaths labels i j).get p).length = labels.length :=
  matrixEntryPaths_path_length labels i j _ (List.get_mem _ p)

/-- 用电路门所用的有限列表指标形式表示矩阵元素的展开。 -/
theorem matrixEntryPaths_sum_get [Fintype ι] [DecidableEq ι] [Semiring R]
    (A : σ → Matrix ι ι R) (labels : List σ) (i j : ι) :
    (∑ p : Fin (matrixEntryPaths labels i j).length,
      (((matrixEntryPaths labels i j).get p).map
        (fun e => A e.1 e.2.1 e.2.2)).prod) = ((labels.map A).prod) i j := by
  calc
    _ = ((matrixEntryPaths labels i j).map
        (fun p => (p.map (fun e => A e.1 e.2.1 e.2.2)).prod)).sum := by
      simpa only [List.get_eq_getElem] using
        (Fin.sum_univ_fun_getElem (matrixEntryPaths labels i j)
          (fun p : List (σ × ι × ι) =>
            (p.map (fun e => A e.1 e.2.1 e.2.2)).prod))
    _ = _ := matrixEntryPaths_sum_prod A labels i j

/-- 可先对各个连续分块内的矩阵求积，再计算整个序列的乘积。 -/
theorem matrix_block_prod [Fintype ι] [DecidableEq ι] [Semiring R]
    (A : σ → Matrix ι ι R) (blocks : List (List σ)) :
    (blocks.map (fun block => (block.map A).prod)).prod =
      (blocks.flatten.map A).prod := by
  simp only [List.map_flatten, List.prod_flatten, List.map_map, Function.comp_def]

/-- 枚举分块指标列表并选取对应分块，即可还原原来的分块列表。 -/
theorem map_block_get_finRange {β : Type*} (blocks : List (List σ))
    (f : List σ → β) :
    (List.finRange blocks.length).map (fun b => f (blocks.get b)) = blocks.map f := by
  conv_rhs => rw [← List.map_get_finRange blocks]
  rw [List.map_map]
  rfl

/-- 对各连续分块中的矩阵乘积应用路径展开。 -/
theorem matrix_blocks_sum_get [Fintype ι] [DecidableEq ι] [Semiring R]
    (A : σ → Matrix ι ι R) (blocks : List (List σ)) (i j : ι) :
    (∑ p : Fin (matrixEntryPaths (List.finRange blocks.length) i j).length,
      (((matrixEntryPaths (List.finRange blocks.length) i j).get p).map
        (fun e => (((blocks.get e.1).map A).prod) e.2.1 e.2.2)).prod) =
      ((blocks.flatten.map A).prod) i j := by
  have h := matrixEntryPaths_sum_get
    (fun b : Fin blocks.length => ((blocks.get b).map A).prod)
    (List.finRange blocks.length) i j
  have he := map_block_get_finRange blocks (fun block => (block.map A).prod)
  rw [he, matrix_block_prod A blocks] at h
  exact h

end Problem335

end

end OAI
