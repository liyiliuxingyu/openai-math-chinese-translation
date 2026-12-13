import Mathlib
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

/-! 用于吸收低奇次估计中常数损失的一致最终小量估计。
阈值与因子的次数无关，也与给定包络以下的
参数 `q` 的具体取值无关。 -/

open Filter

namespace Problem335

/-- 对包络以下的所有取值，多项式衰减的包络都能一致地吸收任意固定正幂
及固定的非负乘法常数。 -/
theorem eventually_small_power_of_envelope (a b C : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hC : 0 ≤ C) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ q : ℝ, 0 ≤ q →
      q ≤ (n : ℝ) ^ (-a) → C * q ^ b ≤ 1 := by
  have hlim : Tendsto (fun n : ℕ => C * (n : ℝ) ^ (-(a * b)))
      atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul
      ((tendsto_rpow_neg_atTop (mul_pos ha hb)).comp
        tendsto_natCast_atTop_atTop)
  have hevent : ∀ᶠ n : ℕ in atTop,
      C * (n : ℝ) ^ (-(a * b)) < 1 :=
    hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hevent
  refine ⟨N, ?_⟩
  intro n hn q hq henv
  calc
    C * q ^ b ≤ C * ((n : ℝ) ^ (-a)) ^ b :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hq henv hb.le) hC
    _ = C * (n : ℝ) ^ (-(a * b)) := by
      rw [← Real.rpow_mul (Nat.cast_nonneg n)]
      congr 2
      ring
    _ ≤ 1 := (hN n hn).le

/-- 适用于所有低奇次的精确最终小量假设。 -/
theorem eventually_odd_degree_smallness :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ q : ℝ, 0 ≤ q →
      q ≤ (n : ℝ) ^ (-(2 / 5 : ℝ)) →
      5 * q ^ (3 / 16 : ℝ) ≤ 1 := by
  exact eventually_small_power_of_envelope (2 / 5) (3 / 16) 5
    (by norm_num) (by norm_num) (by norm_num)

end Problem335

end OAI
