import OAI.Algebra.DepthFive.ActualCircuitRank
import OAI.Algebra.DepthFive.ActualImmRank
import OAI.Algebra.DepthFive.LowerAsymptotics
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

/-! 由归一化 IMM 矩阵在参数充分大时的秩和二阶迹估计
推出电路规模下界。 -/

noncomputable section

namespace Problem335

open LowerParameters

/-- 将所选参数下 IMM 秩在参数充分大时的下界与
已证明的电路上界结合，便得到关于复数域上电路规模的确切结论。 -/
theorem complex_depth_five_lower_bound_of_eventual_rank_lower (C : ℝ)
    (hlower : ∀ᶠ n : ℕ in Filter.atTop,
      rankDimension n * Real.exp (-C * Real.sqrt (n : ℝ)) ≤
        rankData n (imm ℂ n)) :
    ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → ∀ c : Depth5Circuit ℂ n,
      circuitValue c = imm ℂ n →
      (n : ℝ) ^ (Real.sqrt (n : ℝ) / 400) ≤ (circuitSize c : ℝ) := by
  obtain ⟨Nlower, hNlower⟩ := Filter.eventually_atTop.mp hlower
  obtain ⟨Nupper, hNupper⟩ := exists_rankData_circuit_upper_cutoff
  obtain ⟨Nnumeric, hNnumeric⟩ :=
    eventual_size_lower_bound_of_rank_bounds C (24 + 4 * Real.log 5)
  refine ⟨max 4 (max Nlower (max Nupper Nnumeric)), ?_⟩
  intro n hn c hc
  have hn4 : 4 ≤ n := (le_max_left _ _).trans hn
  have hnlo : Nlower ≤ n :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hnup : Nupper ≤ n :=
    (le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hnnum : Nnumeric ≤ n :=
    (le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  apply hNnumeric n hnnum (circuitSize c) (rankDimension n)
    (rankData n (imm ℂ n)) (Nat.cast_nonneg _) (rankDimension_pos hn4)
    (hNlower n hnlo)
  simpa only [hc] using hNupper n hnup c hc

/-- 二阶迹的界与一阶迹及电路的
估计相结合，可以推出复数域上的电路规模下界。 -/
theorem complex_depth_five_lower_bound_of_eventual_second_trace (C : ℝ)
    (hsecond : ∀ᶠ n : ℕ in Filter.atTop, ∀ hn : 16 ≤ n,
      (((immNormalizedMatrix n
          (balancedLayer (Nat.le_trans (by decide : 4 ≤ 16) hn)) (a n) (b n)).conjTranspose *
        immNormalizedMatrix n
          (balancedLayer (Nat.le_trans (by decide : 4 ≤ 16) hn)) (a n) (b n)) ^ 2).trace.re ≤
        rankDimension n * rankMomentScale n ^ 2 *
          Real.exp (C * Real.sqrt (n : ℝ))) :
    ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → ∀ c : Depth5Circuit ℂ n,
      circuitValue c = imm ℂ n →
      (n : ℝ) ^ (Real.sqrt (n : ℝ) / 400) ≤ (circuitSize c : ℝ) := by
  apply complex_depth_five_lower_bound_of_eventual_rank_lower (128 + C)
  filter_upwards [hsecond, Filter.eventually_ge_atTop 16] with n hn hlarge
  simpa only [neg_mul] using
    rankData_imm_lower_of_second_trace_bound hlarge C (hn hlarge)

end Problem335

end

end OAI
