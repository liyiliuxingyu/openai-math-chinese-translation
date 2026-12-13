import OAI.Algebra.DepthFive.WordRuns
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

/-! 由连续 true 位置组成的块，以及精确的块数和乘积分解。 -/

open scoped BigOperators

namespace Problem335.WordRuns

variable {α : Type*}

/-- 在 false 位置将列表分段，保留可能为空的初始块。 -/
def splitTrueAux (p : α → Bool) : List α → List α × List (List α)
  | [] => ([], [])
  | a :: l =>
    let q := splitTrueAux p l
    if p a then (a :: q.1, q.2) else ([], q.1 :: q.2)

/-- 满足 `p` 的位置构成的非空极大连续块。 -/
def trueBlocks (p : α → Bool) (l : List α) : List (List α) :=
  let q := splitTrueAux p l
  (q.1 :: q.2).filter (fun b => !b.isEmpty)

@[simp] theorem splitTrueAux_fst_nil_cons (p : α → Bool) (a : α) (l : List α) :
    (splitTrueAux p (a :: l)).1 = [] ↔ p a = false := by
  cases hp : p a <;> simp [splitTrueAux, hp]

/-- 初始块确实是前缀，即使它为空也如此。 -/
theorem splitTrueAux_fst_prefix (p : α → Bool) (l : List α) :
    (splitTrueAux p l).1 <+: l := by
  induction l with
  | nil => simp [splitTrueAux]
  | cons a l ih =>
    cases hp : p a <;> simp [splitTrueAux, hp, ih]

/-- 分段既不会丢失也不会重复任何选中的位置。 -/
theorem splitTrueAux_flatten (p : α → Bool) (l : List α) :
    (splitTrueAux p l).1 ++ (splitTrueAux p l).2.flatten = l.filter p := by
  induction l with
  | nil => simp [splitTrueAux]
  | cons a l ih =>
    cases hp : p a <;> simp [splitTrueAux, hp, ih]

@[simp] theorem trueBlocks_flatten (p : α → Bool) (l : List α) :
    (trueBlocks p l).flatten = l.filter p := by
  simpa [trueBlocks, List.flatten_filter_not_isEmpty] using splitTrueAux_flatten p l

/-- 每个保留的块都非空。 -/
theorem trueBlocks_ne_nil (p : α → Bool) (l : List α) {b : List α}
    (hb : b ∈ trueBlocks p l) : b ≠ [] := by
  have h := (List.mem_filter.mp hb).2
  simpa using h

private theorem splitTrueAux_infix (p : α → Bool) (l : List α) :
    ∀ b ∈ (splitTrueAux p l).1 :: (splitTrueAux p l).2, b <:+: l := by
  induction l with
  | nil => simp [splitTrueAux]
  | cons a l ih =>
    intro b hb
    cases hp : p a with
    | false =>
      simp only [splitTrueAux, hp, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hb
      rcases hb with rfl | hb
      · exact List.nil_infix
      · exact List.infix_cons (ih _ (List.mem_cons.mpr hb))
    | true =>
      simp only [splitTrueAux, hp, ↓reduceIte, List.mem_cons] at hb
      rcases hb with rfl | hb
      · exact (show a :: (splitTrueAux p l).1 <+: a :: l from
          List.cons_prefix_cons.mpr ⟨rfl, splitTrueAux_fst_prefix p l⟩).isInfix
      · exact List.infix_cons (ih _ (List.mem_cons_of_mem _ hb))

/-- 每个 true 块都是原有序列表中的一个连续区间。 -/
theorem trueBlocks_infix (p : α → Bool) (l : List α) {b : List α}
    (hb : b ∈ trueBlocks p l) : b <:+: l :=
  splitTrueAux_infix p l b (List.mem_filter.mp hb).1

/-- true 块的每个成员都满足选择谓词。 -/
theorem trueBlocks_all_true (p : α → Bool) (l : List α) {b : List α}
    (hb : b ∈ trueBlocks p l) {a : α} (ha : a ∈ b) : p a = true := by
  have hmem : a ∈ (trueBlocks p l).flatten := List.mem_flatten.mpr ⟨b, hb, ha⟩
  rw [trueBlocks_flatten] at hmem
  exact (List.mem_filter.mp hmem).2

/-- 加入一个字母，或者会延长首块，或者会新建一个块。 -/
theorem trueBlocks_length_cons (p : α → Bool) (a : α) (l : List α) :
    (trueBlocks p (a :: l)).length = (trueBlocks p l).length +
      if p a = true ∧ (splitTrueAux p l).1 = [] then 1 else 0 := by
  unfold trueBlocks
  cases hq : splitTrueAux p l with
  | mk r rs =>
    cases hp : p a <;> cases r <;> simp [splitTrueAux, hp, hq]

/-- 对于非空的字位置列表，块数就是 true 游程数。 -/
theorem trueBlocks_ofFn_length {n : ℕ} (w : Fin (n + 1) → Bool) :
    (trueBlocks w (List.ofFn id)).length = runCount w := by
  have hgen : ∀ (α : Type) (m : ℕ) (f : Fin (m + 1) → α) (p : α → Bool),
      (trueBlocks p (List.ofFn f)).length = runCount (p ∘ f) := by
    intro α m
    induction m with
    | zero =>
      intro f p
      simp [List.ofFn_succ, List.ofFn_zero, trueBlocks, splitTrueAux, runCount, riseCount]
      cases p (f 0) <;> rfl
    | succ m ih =>
      intro f p
      rw [List.ofFn_succ, trueBlocks_length_cons]
      change (trueBlocks p (List.ofFn (Fin.tail f))).length +
        (if p (f 0) = true ∧ (splitTrueAux p (List.ofFn (Fin.tail f))).1 = []
          then 1 else 0) = runCount (p ∘ f)
      have htail := ih (Fin.tail f) p
      rw [htail]
      have hempty : (splitTrueAux p (List.ofFn (Fin.tail f))).1 = [] ↔
          p (f 1) = false := by
        rw [List.ofFn_succ, splitTrueAux_fst_nil_cons]
        rfl
      simp only [hempty]
      have hb := rise_first_eq_fall_last (p ∘ f)
      have hbt := rise_first_eq_fall_last (p ∘ Fin.tail f)
      have hfall : fallCount (p ∘ f) =
          (if p (f 0) = true ∧ p (f 1) = false then 1 else 0) +
            fallCount (p ∘ Fin.tail f) := by
        have heq : p ∘ f = Fin.cons (p (f 0)) (p ∘ Fin.tail f) := by
          funext i
          cases i using Fin.cases <;> rfl
        rw [heq, fallCount_cons]
        rfl
      have hlast : (p ∘ Fin.tail f) (Fin.last m) = (p ∘ f) (Fin.last (m + 1)) := rfl
      unfold runCount
      rw [hlast] at hbt
      omega
  simpa using hgen (Fin (n + 1)) n (id : Fin (n + 1) → Fin (n + 1)) w

/-- 在选中位置上取的乘积恰好分解为各个 true 块上的乘积之积。 -/
theorem trueBlocks_prod {R : Type*} [Monoid R] (p : α → Bool) (l : List α) (f : α → R) :
    ((l.filter p).map f).prod =
      ((trueBlocks p l).map (fun b => (b.map f).prod)).prod := by
  rw [← trueBlocks_flatten p l, List.map_flatten, List.prod_flatten, List.map_map]
  rfl

/-- 对各区间的统一上界，每个 true 游程恰好贡献一个这样的因子。 -/
theorem selected_prod_le_pow_runCount {n : ℕ} (w : Fin (n + 1) → Bool)
    (f : Fin (n + 1) → ℝ) (B : ℝ) (hf : ∀ i, 0 ≤ f i)
    (hB : ∀ b ∈ trueBlocks w (List.ofFn id), (b.map f).prod ≤ B) :
    (((List.ofFn id).filter w).map f).prod ≤ B ^ runCount w := by
  rw [trueBlocks_prod, ← trueBlocks_ofFn_length]
  have hnonneg : ∀ b ∈ trueBlocks w (List.ofFn id), 0 ≤ (b.map f).prod := by
    intro b hb
    apply List.prod_nonneg
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact hf i
  have h := List.prod_map_le_prod_map₀ (fun b : List (Fin (n + 1)) => (b.map f).prod)
    (fun _ => B) hnonneg hB
  simpa [List.map_const, List.prod_replicate] using h

/-- 块划分也完全保持可加统计量不变。 -/
theorem trueBlocks_sum {R : Type*} [AddMonoid R]
    (p : α → Bool) (l : List α) (g : α → R) :
    ((l.filter p).map g).sum =
      ((trueBlocks p l).map (fun b => (b.map g).sum)).sum := by
  rw [← trueBlocks_flatten p l, List.map_flatten, List.sum_flatten, List.map_map]
  rfl

/-- 对任意另一种层划分，各类的计数均可按 true 块相加。 -/
theorem trueBlocks_countP (p q : α → Bool) (l : List α) :
    ((trueBlocks p l).map (List.countP q)).sum = (l.filter p).countP q := by
  rw [← List.countP_flatten, trueBlocks_flatten]

/-- 游程总长度恰为选中位置的个数。 -/
theorem trueBlocks_sum_length (p : α → Bool) (l : List α) :
    ((trueBlocks p l).map List.length).sum = (l.filter p).length := by
  rw [← List.length_flatten, trueBlocks_flatten]

private theorem prod_run_majorants (B : ℝ) (g : α → ℝ) (bs : List (List α)) :
    (bs.map (fun b => B * Real.exp ((b.map g).sum))).prod =
      B ^ bs.length * Real.exp (((bs.flatten).map g).sum) := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, List.flatten_cons,
      List.map_append, List.sum_append, ih, Real.exp_add, pow_succ]
    ring

/-- 含局部指数损失的区间控制量每个游程相乘一次，
而各项指数损失对每个选中位置只累加一次。 -/
theorem selected_prod_le_pow_runCount_mul_exp {n : ℕ}
    (w : Fin (n + 1) → Bool) (f g : Fin (n + 1) → ℝ) (B : ℝ)
    (hf : ∀ i, 0 ≤ f i)
    (hB : ∀ b ∈ trueBlocks w (List.ofFn id),
      (b.map f).prod ≤ B * Real.exp ((b.map g).sum)) :
    (((List.ofFn id).filter w).map f).prod ≤
      B ^ runCount w * Real.exp ((((List.ofFn id).filter w).map g).sum) := by
  rw [trueBlocks_prod]
  have hnonneg : ∀ b ∈ trueBlocks w (List.ofFn id), 0 ≤ (b.map f).prod := by
    intro b hb
    apply List.prod_nonneg
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact hf i
  have h := List.prod_map_le_prod_map₀ (fun b : List (Fin (n + 1)) => (b.map f).prod)
    (fun b => B * Real.exp ((b.map g).sum)) hnonneg hB
  rwa [prod_run_majorants, trueBlocks_ofFn_length, trueBlocks_flatten] at h

end Problem335.WordRuns

end OAI
