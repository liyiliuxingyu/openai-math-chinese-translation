import OAI.Algebra.DepthFive.ParameterBounds
import OAI.Algebra.DepthFive.CircuitWeightBound
import OAI.Algebra.DepthFive.OddDegreeThreshold
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

noncomputable section

namespace Problem335.LowerParameters

/-- 超过同一个阈值后，实际的整数参数和分析参数同时满足
电路权重估计的全部假设。 -/
theorem exists_weightParameters_cutoff :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → WeightParameters n (s n : ℝ) (q n) := by
  obtain ⟨n₁, h₁⟩ := eventually_admissible
  obtain ⟨n₂, h₂⟩ := eventually_odd_degree_smallness
  refine ⟨max (max n₁ n₂) 64, ?_⟩
  intro n hn
  have hn64 : 64 ≤ n := (le_max_right _ _).trans hn
  have hn4 : 4 ≤ n := by omega
  have hn1 : n₁ ≤ n := (le_max_left n₁ n₂).trans ((le_max_left _ _).trans hn)
  have hn2 : n₂ ≤ n := (le_max_right n₁ n₂).trans ((le_max_left _ _).trans hn)
  have hA := h₁ n hn1
  have hq := q_pos hn4
  have henv := hA.q_upper.trans hA.sqrt_upper_power
  refine ⟨hn64, ?_, hA.s_lower, hA.s_upper, hq,
    hA.q_upper.trans hA.sqrt_upper_half, hA.q_upper, henv, ?_⟩
  · exact_mod_cast s_pos hn4
  · exact h₂ n hn2 (q n) hq.le henv

/-- 将结论应用于实际参数后得到的滤子表述，用于最后合并渐近估计。 -/
theorem eventually_weightParameters :
    ∀ᶠ n : ℕ in Filter.atTop, WeightParameters n (s n : ℝ) (q n) :=
  Filter.eventually_atTop.mpr exists_weightParameters_cutoff

end Problem335.LowerParameters

end

end OAI
