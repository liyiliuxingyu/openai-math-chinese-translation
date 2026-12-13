module
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
public import OAI.NumberTheory.ABC.Effective.Statement
public import Mathlib
import OAI.NumberTheory.ABC.Effective.EffectiveBound
import OAI.NumberTheory.ABC.Effective.OptimalSearch
import OAI.NumberTheory.ABC.Effective.Rational.Deduction
import OAI.NumberTheory.ABC.Effective.OneTarget
import OAI.NumberTheory.ABC.Effective.Line.Nonvanishing

/-!
# 有效 abc 不等式

OpenAI 的论文 *有效 abc 不等式与多项和的例外超曲面* 中的定理 A。
由直线上的不消失性和单目标障碍，在每个充分大的高度上
都能得到根基的一个严格下界。这就为搜索最优乘法常数
提供了停止条件。
-/

namespace OAI.NumberTheory.ABC.Effective

/-- 当高度达到或超过阈值时，根基的对数严格大于
`(1 - η) * log c`。 -/
public theorem log_radical_bound :
  ∀ η : ℝ, 0 < η → η < 1 / 2 → ∀ a b c : ℕ,
    0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    (heightThreshold η : ℝ) ≤ Real.log c →
    (1 - η) * Real.log c < Real.log (radical (a * b * c)) :=
  Rational.log_radical_bound_of_nonvanishing Line.nonvanishing one_target

/-- 定理 A，包括显式不等式和最优乘法常数。若指数增量为有理数，
则可计算出最优值及达到该值的所有三元组。 -/
public theorem effective_abc : EffectiveBound :=
  effective_abc_of_log_radical_bound log_radical_bound

/-- 给出不等式和严格的搜索截止界，并对每个正有理数增量
以可计算的方式枚举所有达到全局最大值的有序对。 -/
public theorem computable_optimal_search :
    (∀ δ : ℝ, 0 < δ → ∀ a b c : ℕ,
      0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ (cutoff δ : ℝ) * (radical (a * b * c) : ℝ) ^ (1 + δ)) ∧
    (∀ δ : ℝ, 0 < δ → ∀ t : ℕ × ℕ, AllowedPair t → cutoff δ ≤ t.1 + t.2 →
      pairRatio δ t < pairRatio δ (1, 1)) ∧
    ∃ pairs : ℕ × ℕ → List (ℕ × ℕ), Computable pairs ∧
      ∀ p q : ℕ, 0 < p → 0 < q →
        let δ : ℝ := (p : ℝ) / q
        pairs (p, q) ≠ [] ∧
        (∀ t, t ∈ pairs (p, q) ↔
          AllowedPair t ∧ ∀ u, AllowedPair u → pairRatio δ u ≤ pairRatio δ t) ∧
        (∀ t ∈ pairs (p, q), t.1 + t.2 < cutoff δ) :=
  ⟨effective_abc.bound, fun δ hd t ht hn =>
    effective_abc.strict δ hd t.1 t.2 (t.1 + t.2) ⟨ht.1, ht.2.1, rfl, ht.2.2⟩ hn,
    optimal_search_of_log_radical_bound log_radical_bound⟩

/-- 指数增量为任意正实数时的显式 abc 不等式。 -/
public theorem explicit_abc_bound (δ : ℝ) (hδ : 0 < δ) (a b c : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hadd : a + b = c) (hcop : Nat.Coprime a b) :
    (c : ℝ) ≤ (cutoff δ : ℝ) * (radical (a * b * c) : ℝ) ^ (1 + δ) :=
  effective_abc.bound δ hδ a b c ha hb hadd hcop

/-- 对每个满足 c 大于或等于截断值的容许三元组，其比值均小于 `(1, 1, 2)` 的比值。 -/
public theorem strict_cutoff (δ : ℝ) (hδ : 0 < δ) (t : RawTriple)
    (ht : Admissible t) (hc : cutoff δ ≤ t.2.2) :
    ratio δ t < ratio δ (1, 1, 2) :=
  effective_abc.strict δ hδ t.1 t.2.1 t.2.2 ht hc

/-- 最小的可用乘法常数由截断值以下的某个三元组取到。 -/
public theorem optimal_multiplier (δ : ℝ) (hδ : 0 < δ) :
    (cut δ).Finite ∧ 0 < optimum δ ∧ IsLeast (multipliers δ) (optimum δ) ∧
      IsGreatest (ratio δ '' cut δ) (optimum δ) :=
  effective_abc.optimal δ hδ

/-- 对正有理数增量，截断值及所有使比值达到最大值的三元组
均可用原始递归函数统一算出。 -/
public theorem primrec_maximizers :
    ∃ (limit : ℕ → ℕ → ℕ) (best : ℕ → ℕ → List RawTriple),
      Primrec₂ limit ∧ Primrec₂ best ∧ ∀ p q : ℕ, 0 < p → 0 < q →
        let δ := (p : ℝ) / q
        limit p q = cutoff δ ∧ best p q ≠ [] ∧
        ∀ t, t ∈ best p q ↔ Admissible t ∧ ratio δ t = optimum δ :=
  ⟨threshold, winners, effective_abc.effective.1, effective_abc.effective.2.1,
    fun p q hp hq => ⟨effective_abc.threshold_eq p q hp hq, effective_abc.enumeration p q hp hq⟩⟩

/-- 当增量为 `p/q` 时，可以用原始递归函数算出最优值的 `q` 次幂（它是有理数），
以及最优值在任意给定精度下的二进有理近似值。 -/
public theorem primrec_optimum :
    ∃ (power : ℕ → ℕ → ℕ × ℕ) (digits : ℕ × ℕ → ℕ → ℕ),
      Primrec₂ power ∧ Primrec₂ digits ∧ ∀ p q : ℕ, 0 < p → 0 < q →
        let δ := (p : ℝ) / q
        let v := power p q
        0 < v.2 ∧ optimum δ ^ q = (v.1 : ℝ) / v.2 ∧
        optimum δ = ((v.1 : ℝ) / v.2) ^ ((q : ℝ)⁻¹) ∧
        ∀ n : ℕ, digits (p, q) n = ⌊optimum δ * 2 ^ n⌋₊ := by
  obtain ⟨_, _, hpower, hdyadic⟩ := effective_abc.effective
  refine ⟨maximumPower, fun x n => dyadic x.2 (maximumPower x.1 x.2) n,
    hpower, ?_, effective_abc.value⟩
  exact hdyadic.comp ((Primrec.snd.comp Primrec.fst).pair
    ((Primrec.comp hpower Primrec.fst).pair Primrec.snd))

end OAI.NumberTheory.ABC.Effective
