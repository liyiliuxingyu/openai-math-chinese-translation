import OAI.Algebra.DepthFive.OccupationParameterBounds
import OAI.Algebra.DepthFive.ParameterBounds
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

noncomputable section
namespace Problem335.LowerParameters

/-- 实际的乘法阶数具有秩方法参数引理所断言的增长率，
无需额外的条件性参数假设。 -/
theorem b_isTheta :
    Asymptotics.IsTheta Filter.atTop (fun n : ℕ => (b n : ℝ))
      (fun n : ℕ => (n : ℝ) ^ 2 * Real.sqrt (n : ℝ)) := by
  apply b_isTheta_of_eventually_beta_bound
  obtain ⟨N, hN⟩ := eventually_q_beta_le_two_div_sqrt
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  exact (hN n hn).2

/-- 同时适用于两个取整阶数的显式增长界。 -/
theorem eventually_order_growth_bounds :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) / 4 ≤ (a n : ℝ) ∧
      (a n : ℝ) ≤ 3 * (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) ∧
      (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) / 4 ≤ (b n : ℝ) ∧
      (b n : ℝ) ≤ 4 * (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) := by
  obtain ⟨N, hN⟩ := eventually_q_beta_le_two_div_sqrt
  refine ⟨max N 16, fun n hn => ?_⟩
  have hn16 : 16 ≤ n := (le_max_right _ _).trans hn
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  exact ⟨a_scale_lower hn16, a_scale_upper hn16, b_scale_lower hn16,
    b_scale_upper_of_beta_bound hn16 (hN n hnN).2⟩

end Problem335.LowerParameters

end

end OAI
