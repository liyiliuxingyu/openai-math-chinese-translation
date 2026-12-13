import Mathlib
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

noncomputable section
open scoped BigOperators

namespace Problem335

/-- 分层路径的带符号占据数移位。 -/
def pathShift {α : Type*} {n : ℕ} (sgn : Fin n → ℤ)
    (p : Fin (n + 1) → α) : (Fin n × α × α) →₀ ℤ :=
  ∑ t, Finsupp.single (t, p t.castSucc, p t.succ) (sgn t)

/-- 某一层中的坐标只能来自该层。 -/
theorem pathShift_apply {α : Type*} [DecidableEq α] {n : ℕ} (sgn : Fin n → ℤ)
    (p : Fin (n + 1) → α) (t : Fin n) (a b : α) :
    pathShift sgn p (t, a, b) =
      if (p t.castSucc, p t.succ) = (a, b) then sgn t else 0 := by
  classical
  unfold pathShift
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single t]
  · simp [Finsupp.single_apply]
  · intro j hj hjt
    simp [hjt]
  · simp

/-- 非零的带符号移位保留了其路径每条边的信息。 -/
theorem pathShift_eq_imp_edges_eq {α : Type*} {n : ℕ}
    (sgn : Fin n → ℤ) (hs : ∀ t, sgn t ≠ 0)
    {p q : Fin (n + 1) → α} (heq : pathShift sgn p = pathShift sgn q)
    (t : Fin n) :
    (p t.castSucc, p t.succ) = (q t.castSucc, q t.succ) := by
  classical
  have h := congrArg (fun f => f (t, p t.castSucc, p t.succ)) heq
  rw [pathShift_apply, pathShift_apply] at h
  simp only [ite_true] at h
  split_ifs at h with he
  · exact he.symm
  · exact False.elim (hs t h)

/-- 即使是长度为零的路径，也由起点与移位确定。 -/
theorem pathShift_eq_imp_eq_of_start_eq {α : Type*} {n : ℕ}
    (sgn : Fin n → ℤ) (hs : ∀ t, sgn t ≠ 0)
    {p q : Fin (n + 1) → α} (hstart : p 0 = q 0)
    (heq : pathShift sgn p = pathShift sgn q) : p = q := by
  funext i
  refine Fin.cases hstart (fun j => ?_) i
  exact congrArg Prod.snd (pathShift_eq_imp_edges_eq sgn hs heq j)

/-- 对于正长度路径，不需要端点假设。 -/
theorem pathShift_injective {α : Type*} {n : ℕ} (hn : 0 < n)
    (sgn : Fin n → ℤ) (hs : ∀ t, sgn t ≠ 0) :
    Function.Injective (pathShift (α := α) sgn) := by
  intro p q heq
  apply pathShift_eq_imp_eq_of_start_eq sgn hs _ heq
  have h := congrArg Prod.fst (pathShift_eq_imp_edges_eq sgn hs heq ⟨0, hn⟩)
  simpa using h

/-- 将路径移位平移同一个输入占据数向量不会使不同路径重合。 -/
theorem translated_pathShift_injective {α : Type*} {n : ℕ} (hn : 0 < n)
    (sgn : Fin n → ℤ) (hs : ∀ t, sgn t ≠ 0)
    (input : (Fin n × α × α) →₀ ℤ) :
    Function.Injective (fun p : Fin (n + 1) → α => input + pathShift sgn p) := by
  intro p q heq
  exact pathShift_injective hn sgn hs (add_left_cancel heq)

/-- 四条路径移位的全局相容性恰好等价于在
 每一层上分别相容。非零符号相消，因此局部条件
 与该层是作微分还是作乘法无关。 -/
theorem pathShift_sub_eq_iff {α : Type*} {n : ℕ}
    (sgn : Fin n → ℤ) (hs : ∀ t, sgn t ≠ 0)
    (p q r s : Fin (n + 1) → α) :
    pathShift sgn p - pathShift sgn q = pathShift sgn r - pathShift sgn s ↔
      ∀ t : Fin n,
        Finsupp.single (p t.castSucc, p t.succ) (1 : ℤ) -
          Finsupp.single (q t.castSucc, q t.succ) 1 =
        Finsupp.single (r t.castSucc, r t.succ) 1 -
          Finsupp.single (s t.castSucc, s t.succ) 1 := by
  classical
  constructor
  · intro heq t
    ext ab
    rcases ab with ⟨a, b⟩
    have h := congrArg (fun f => f (t, a, b)) heq
    simp only [Finsupp.sub_apply, pathShift_apply] at h
    apply mul_left_cancel₀ (hs t)
    simpa only [Finsupp.sub_apply, Finsupp.single_apply, mul_sub, mul_ite,
      mul_one, mul_zero] using h
  · intro heq
    ext tab
    rcases tab with ⟨t, a, b⟩
    have h := congrArg (fun f => sgn t * f (a, b)) (heq t)
    simpa only [Finsupp.sub_apply, pathShift_apply, Finsupp.single_apply,
      mul_sub, mul_ite, mul_one, mul_zero] using h

end Problem335

end

end OAI
