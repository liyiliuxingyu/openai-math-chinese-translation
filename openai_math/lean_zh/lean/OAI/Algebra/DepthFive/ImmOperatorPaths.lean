import OAI.Algebra.DepthFive.Basic
import OAI.Algebra.DepthFive.MatrixPaths
import OAI.Algebra.DepthFive.MixedOperator
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

noncomputable section
open scoped BigOperators

namespace Problem335

open MvPolynomial

/-- 枚举带标号的矩阵路径时，边列表不会重复。 -/
private theorem immOperatorPaths_enumeration_nodup {σ ι : Type*} [Fintype ι] [DecidableEq ι]
    (labels : List σ) (i j : ι) : (matrixEntryPaths labels i j).Nodup := by
  induction labels generalizing i with
  | nil => by_cases hij : i = j <;> simp [matrixEntryPaths, hij]
  | cons t ts ih =>
    cases ts with
    | nil => simp [matrixEntryPaths]
    | cons u us =>
      rw [matrixEntryPaths, List.nodup_flatMap]
      constructor
      · intro k hk
        exact List.Nodup.map (fun p q h => (List.cons.inj h).2) (ih k)
      · apply (Finset.nodup_toList _).pairwise_of_forall_ne
        intro a ha b hb hab p hp hq
        obtain ⟨q, hq', rfl⟩ := List.mem_map.mp hp
        obtain ⟨r, hr, heq⟩ := List.mem_map.mp hq
        simp only [List.cons.injEq, Prod.mk.injEq] at heq
        exact hab heq.1.2.2.symm

/-- 对端点所对应的 IMM 条目有贡献的典范带标号路径。 -/
def immPaths (n : ℕ) (hn : 0 < n) : List (List (Fin n × Fin n × Fin n)) :=
  matrixEntryPaths (List.finRange n) ⟨0, hn⟩ ⟨0, hn⟩

/-- 每条 IMM 路径按层的顺序在每层恰好使用一个坐标。 -/
theorem immPaths_labels (n : ℕ) (hn : 0 < n)
    (p : List (Fin n × Fin n × Fin n)) (hp : p ∈ immPaths n hn) :
    p.map Prod.fst = List.finRange n :=
  matrixEntryPaths_labels _ _ _ _ hp

/-- 不同的路径指标选出不同的边列表。 -/
theorem immPaths_get_injective (n : ℕ) (hn : 0 < n) :
    Function.Injective (immPaths n hn).get := by
  apply List.nodup_iff_injective_get.mp
  exact immOperatorPaths_enumeration_nodup _ _ _

/-- 端点路径的条数为 `n^(n-1)`。 -/
theorem immPaths_length (n : ℕ) (hn : 0 < n) :
    (immPaths n hn).length = n ^ (n - 1) := by
  unfold immPaths
  rw [matrixEntryPaths_length _ (by simpa using (Nat.ne_of_gt hn))]
  simp

variable {K : Type*} [CommSemiring K]

/-- 端点 IMM 多项式是其带标号路径单项式之和。 -/
theorem imm_eq_sum_path_products (n : ℕ) (hn : 0 < n) :
    imm K n = ((immPaths n hn).map fun p => (p.map (X (R := K))).prod).sum := by
  have h := matrixEntryPaths_sum_prod (immLayer K n) (List.finRange n)
    (⟨0, hn⟩ : Fin n) (⟨0, hn⟩ : Fin n)
  simp only [imm, dite_eq_left hn, List.ofFn_eq_map]
  exact h.symm

/-- 完整的 IMM 多项式算子是各路径上边算子乘积之和。 -/
theorem mixedOperator_imm_eq_sum_paths (n : ℕ) (hn : 0 < n)
    (isV : (Fin n × Fin n × Fin n) → Bool) :
    mixedOperator (K := K) isV (imm K n) =
      ((immPaths n hn).map fun p =>
        (p.map (variableOperator (K := K) isV)).prod).sum := by
  rw [imm_eq_sum_path_products n hn, map_list_sum]
  simp only [List.map_map, Function.comp_def, map_list_prod, mixedOperator_X]

/-- 每条 IMM 路径内部都没有重复的变量。 -/
theorem immPaths_nodup (n : ℕ) (hn : 0 < n)
    (p : List (Fin n × Fin n × Fin n)) (hp : p ∈ immPaths n hn) : p.Nodup := by
  apply List.Nodup.of_map Prod.fst
  rw [immPaths_labels n hn p hp]
  exact List.nodup_finRange n

/-- 以路径所成的有限类型为指标的算子展开式。 -/
theorem mixedOperator_imm_eq_sum_paths_fin (n : ℕ) (hn : 0 < n)
    (isV : (Fin n × Fin n × Fin n) → Bool) :
    mixedOperator (K := K) isV (imm K n) =
      ∑ p : Fin (immPaths n hn).length,
        (((immPaths n hn).get p).map (variableOperator (K := K) isV)).prod := by
  rw [mixedOperator_imm_eq_sum_paths n hn isV]
  symm
  simpa only [List.get_eq_getElem] using
    (Fin.sum_univ_fun_getElem (immPaths n hn)
      (fun p => (p.map (variableOperator (K := K) isV)).prod))

/-- IMM 算子的作用等于各条路径的作用之和。 -/
theorem mixedOperator_imm_apply_eq_sum_paths (n : ℕ) (hn : 0 < n)
    (isV : (Fin n × Fin n × Fin n) → Bool)
    (f : MvPolynomial (Fin n × Fin n × Fin n) K) :
    mixedOperator isV (imm K n) f =
      ∑ p : Fin (immPaths n hn).length,
        ((((immPaths n hn).get p).map (variableOperator isV)).prod) f := by
  rw [mixedOperator_imm_eq_sum_paths_fin n hn isV, LinearMap.sum_apply]

/-- IMM 算子的系数为路径系数的有限和。 -/
theorem coeff_mixedOperator_imm_eq_sum_paths (n : ℕ) (hn : 0 < n)
    (isV : (Fin n × Fin n × Fin n) → Bool)
    (f : MvPolynomial (Fin n × Fin n × Fin n) K)
    (d : (Fin n × Fin n × Fin n) →₀ ℕ) :
    (mixedOperator isV (imm K n) f).coeff d =
      ∑ p : Fin (immPaths n hn).length,
        (((((immPaths n hn).get p).map (variableOperator isV)).prod) f).coeff d := by
  rw [mixedOperator_imm_apply_eq_sum_paths n hn isV f, coeff_sum]

/-- 在选定的内部顶点两端补上两个固定端点。 -/
def immInternalPathVertices (d : ℕ) (p : Fin d → Fin (d + 1)) :
    Fin (d + 2) → Fin (d + 1) :=
  Fin.cons (α := fun _ => Fin (d + 1)) 0 (Fin.snoc p 0)

/-- 与内部顶点元组相对应的边列表。 -/
def immInternalPathEdges (d : ℕ) (p : Fin d → Fin (d + 1)) :
    List (Fin (d + 1) × Fin (d + 1) × Fin (d + 1)) :=
  List.ofFn fun t : Fin (d + 1) =>
    (t, Fin.cons (α := fun _ => Fin (d + 1)) 0 p t,
      Fin.snoc (α := fun _ => Fin (d + 1)) p 0 t)

@[simp] theorem immInternalPathVertices_start (d : ℕ) (p : Fin d → Fin (d + 1)) :
    immInternalPathVertices d p 0 = 0 := by
  simp [immInternalPathVertices]

@[simp] theorem immInternalPathVertices_end (d : ℕ) (p : Fin d → Fin (d + 1)) :
    immInternalPathVertices d p (Fin.last (d + 1)) = 0 := by
  simp [immInternalPathVertices]

@[simp] theorem immInternalPathVertices_castSucc (d : ℕ)
    (p : Fin d → Fin (d + 1)) (t : Fin (d + 1)) :
    immInternalPathVertices d p t.castSucc =
      Fin.cons (α := fun _ => Fin (d + 1)) 0 p t := by
  simp [immInternalPathVertices, Fin.cons_snoc_eq_snoc_cons]

@[simp] theorem immInternalPathVertices_succ (d : ℕ)
    (p : Fin d → Fin (d + 1)) (t : Fin (d + 1)) :
    immInternalPathVertices d p t.succ =
      Fin.snoc (α := fun _ => Fin (d + 1)) p 0 t := by
  simp [immInternalPathVertices]

/-- 补上端点后，不同的内部路径仍然不同。 -/
theorem immInternalPathVertices_injective (d : ℕ) :
    Function.Injective (immInternalPathVertices d) := by
  intro p q h
  funext t
  have hh := congrFun h t.castSucc.succ
  simpa [immInternalPathVertices] using hh

/-- 在边列表中，每一层都作为第一坐标恰好出现一次。 -/
theorem immInternalPathEdges_labels (d : ℕ) (p : Fin d → Fin (d + 1)) :
    (immInternalPathEdges d p).map Prod.fst = List.finRange (d + 1) := by
  rw [immInternalPathEdges, List.map_ofFn]
  exact List.ofFn_id _

/-- 由内部顶点确定的边列表中没有重复变量。 -/
theorem immInternalPathEdges_nodup (d : ℕ) (p : Fin d → Fin (d + 1)) :
    (immInternalPathEdges d p).Nodup := by
  apply List.Nodup.of_map Prod.fst
  rw [immInternalPathEdges_labels]
  exact List.nodup_finRange _

/-- 利用内部顶点的典范元组给出的 IMM 展开式。 -/
theorem imm_succ_eq_sum_internal_paths (d : ℕ) :
    imm K (d + 1) = ∑ p : Fin d → Fin (d + 1),
      ((immInternalPathEdges d p).map (X (R := K))).prod := by
  simp only [imm, Nat.succ_pos, dite_eq_left]
  rw [matrix_ofFn_prod_eq_sum_paths]
  simp [immInternalPathEdges, List.map_ofFn, Function.comp_def, immLayer]

/-- 将实际 IMM 算子写成对内部顶点元组的求和。 -/
theorem mixedOperator_imm_succ_eq_sum_internal_paths (d : ℕ)
    (isV : (Fin (d + 1) × Fin (d + 1) × Fin (d + 1)) → Bool) :
    mixedOperator (K := K) isV (imm K (d + 1)) =
      ∑ p : Fin d → Fin (d + 1),
        ((immInternalPathEdges d p).map (variableOperator (K := K) isV)).prod := by
  rw [imm_succ_eq_sum_internal_paths d, map_sum]
  apply Finset.sum_congr rfl
  intro p hp
  simp only [map_list_prod, List.map_map, Function.comp_def, mixedOperator_X]

end Problem335

end

end OAI
