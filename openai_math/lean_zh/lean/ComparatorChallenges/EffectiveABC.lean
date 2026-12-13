module
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
public import Mathlib

/-! # 有效的 abc 不等式与最优乘法常数 -/

@[expose] public section

namespace OAI.NumberTheory.ABC

/-- 所有不同素因子的乘积。 -/
def radical (n : ℕ) : ℕ := n.primeFactors.prod id

namespace Effective

/-! ## 常数 -/

/-- 与指数增量 δ 对应的根基节省量参数。 -/
noncomputable def eta (δ : ℝ) : ℝ := δ / (1 + 2 * δ)

/-- 显式界所用的 Witt 向量长度参数。 -/
noncomputable def wittLength (η : ℝ) : ℕ := 2 ^ ⌈64000 / η⌉₊

/-- 显式界所用的数位个数。 -/
noncomputable def digitCount (η : ℝ) : ℕ := 2 ^ ((wittLength η) ^ 50)

/-- 高度阈值。 -/
noncomputable def heightThreshold (η : ℝ) : ℕ := 2 ^ ((digitCount η) ^ 3)

/-- 指数增量为 `δ` 时的截断值，该值同时也是一个可用的乘法常数。 -/
noncomputable def cutoff (δ : ℝ) : ℕ := 3 ^ heightThreshold (eta δ)

/-! ## 最优值 -/

/-- 有序三元组 (a, b, c)。 -/
abbrev RawTriple := ℕ × ℕ × ℕ

/-- 本原正整数三元组，两个加数之间不要求有大小次序。 -/
abbrev Admissible (t : RawTriple) : Prop :=
  0 < t.1 ∧ 0 < t.2.1 ∧ t.1 + t.2.1 = t.2.2 ∧ Nat.Coprime t.1 t.2.1

/-- 由 c 严格小于截断值的三元组组成的有限搜索空间。 -/
def cut (δ : ℝ) : Set RawTriple := {t | Admissible t ∧ t.2.2 < cutoff δ}

/-- 用于比较三元组的比值。 -/
noncomputable def ratio (δ : ℝ) (t : RawTriple) : ℝ :=
  (t.2.2 : ℝ) / (radical (t.1 * t.2.1 * t.2.2) : ℝ) ^ (1 + δ)

/-- 截断值以下各三元组对应比值的上确界。 -/
noncomputable def optimum (δ : ℝ) : ℝ := sSup (ratio δ '' cut δ)

/-- 对所有三元组均适用的乘法常数。 -/
def multipliers (δ : ℝ) : Set ℝ :=
  {C | ∀ a b c : ℕ, Admissible (a, b, c) →
    (c : ℝ) ≤ C * (radical (a * b * c) : ℝ) ^ (1 + δ)}

/-- 当高度达到或超过阈值时，根基的对数严格大于
`(1 - η) * log c`。 -/
theorem log_radical_bound :
  ∀ η : ℝ, 0 < η → η < 1 / 2 → ∀ a b c : ℕ,
    0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    (heightThreshold η : ℝ) ≤ Real.log c →
    (1 - η) * Real.log c < Real.log (radical (a * b * c)) := by
  sorry

/-- 指数增量为任意正实数时的显式 abc 不等式。 -/
theorem explicit_abc_bound (δ : ℝ) (hδ : 0 < δ) (a b c : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hadd : a + b = c) (hcop : Nat.Coprime a b) :
    (c : ℝ) ≤ (cutoff δ : ℝ) * (radical (a * b * c) : ℝ) ^ (1 + δ) := by
  sorry

/-- 对每个满足 c 大于或等于截断值的容许三元组，其比值均小于 `(1, 1, 2)` 的比值。 -/
theorem strict_cutoff (δ : ℝ) (hδ : 0 < δ) (t : RawTriple)
    (ht : Admissible t) (hc : cutoff δ ≤ t.2.2) :
    ratio δ t < ratio δ (1, 1, 2) := by
  sorry

/-- 最小的可用乘法常数由截断值以下的某个三元组取到。 -/
theorem optimal_multiplier (δ : ℝ) (hδ : 0 < δ) :
    (cut δ).Finite ∧ 0 < optimum δ ∧ IsLeast (multipliers δ) (optimum δ) ∧
      IsGreatest (ratio δ '' cut δ) (optimum δ) := by
  sorry

/-- 对正有理数增量，截断值及所有使比值达到最大值的三元组
均可用原始递归函数统一算出。 -/
theorem primrec_maximizers :
    ∃ (limit : ℕ → ℕ → ℕ) (best : ℕ → ℕ → List RawTriple),
      Primrec₂ limit ∧ Primrec₂ best ∧ ∀ p q : ℕ, 0 < p → 0 < q →
        let δ := (p : ℝ) / q
        limit p q = cutoff δ ∧ best p q ≠ [] ∧
        ∀ t, t ∈ best p q ↔ Admissible t ∧ ratio δ t = optimum δ := by
  sorry

/-- 当增量为 `p/q` 时，可以用原始递归函数算出最优值的 `q` 次幂（它是有理数），
以及最优值在任意给定精度下的二进有理近似值。 -/
theorem primrec_optimum :
    ∃ (power : ℕ → ℕ → ℕ × ℕ) (digits : ℕ × ℕ → ℕ → ℕ),
      Primrec₂ power ∧ Primrec₂ digits ∧ ∀ p q : ℕ, 0 < p → 0 < q →
        let δ := (p : ℝ) / q
        let v := power p q
        0 < v.2 ∧ optimum δ ^ q = (v.1 : ℝ) / v.2 ∧
        optimum δ = ((v.1 : ℝ) / v.2) ^ ((q : ℝ)⁻¹) ∧
        ∀ n : ℕ, digits (p, q) n = ⌊optimum δ * 2 ^ n⌋₊ := by
  sorry

end Effective

end OAI.NumberTheory.ABC
