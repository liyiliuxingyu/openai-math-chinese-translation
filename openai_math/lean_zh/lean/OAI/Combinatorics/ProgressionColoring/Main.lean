import OAI.Combinatorics.ProgressionColoring.CyclicWitness
import OAI.Combinatorics.ProgressionColoring.UniformTransfer
import OAI.Combinatorics.ProgressionColoring.LargeColorConsequences
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

namespace QuantitativeVanDerWaerden

open Filter

/-- 对所有颜色数一致成立的绝对定量下界。 -/
theorem uniform_lower_bound :
    ∃ K : ℕ, ∀ k ≥ K, ∀ r ≥ 2,
      (k : ℝ) ^ ((1 / 100000 : ℝ) * k * (Nat.log 2 r : ℝ)) < (W r k : ℝ) := by
  exact uniform_lower_of_cyclicLowerBound exists_cyclic_coloring

/-- 用以二为底的实对数的向下取整值表述的同一界。 -/
theorem uniform_lower_bound_floor :
    ∃ K : ℕ, ∀ k ≥ K, ∀ (r : ℕ), r ≥ 2 →
      (k : ℝ) ^ ((1 / 100000 : ℝ) * k *
        (⌊Real.log (r : ℝ) / Real.log 2⌋₊ : ℝ)) < (W r k : ℝ) := by
  obtain ⟨K, hK⟩ := uniform_lower_bound
  refine ⟨K, ?_⟩
  intro k hk r hr
  rw [← natLog_two_eq_floor_log]
  exact hK k hk r hr

/-- 用常数的存在性来表述，采用统一的绝对阈值。 -/
theorem exists_uniform_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, ∀ k ≥ K, ∀ r ≥ 2,
      (k : ℝ) ^ (c * k * (Nat.log 2 r : ℝ)) < (W r k : ℝ) := by
  exact ⟨1 / 100000, by norm_num, uniform_lower_bound⟩

/-- 对每个固定且至少为二的颜色数，整个 k 次方根序列都趋于正无穷。 -/
theorem kthRoot_tendsto {r : ℕ} (hr : 2 ≤ r) :
    Tendsto (fun k : ℕ => (W r k : ℝ) ^ (1 / (k : ℝ))) atTop atTop := by
  exact kthRoot_tendsto_of_cyclicLowerBound (c := 1 / 100000)
    (by norm_num) exists_cyclic_coloring hr

/-- 对所有至少为二的颜色数取下确界，所得序列仍趋于正无穷。 -/
theorem length_rate_tendsto :
    Tendsto (fun k : ℕ => ⨅ r : {r : ℕ // 2 ≤ r},
      Real.log (W r.val k : ℝ) / ((k : ℝ) * Real.log (r.val : ℝ))) atTop atTop := by
  exact length_rate_tendsto_of_cyclicLowerBound (c := 1 / 100000)
    (by norm_num) exists_cyclic_coloring

end QuantitativeVanDerWaerden

end OAI
