import OAI.Algebra.DepthFive.ConfiguredRankData
import OAI.Algebra.DepthFive.SecondMomentNormalization
import OAI.Algebra.DepthFive.MomentLossParameters
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

/-! 给定配置下第二迹的精确归一化与一致数值损失。
这里特意将实际的迹到路径的不等式保留为显式前提。 -/

noncomputable section

namespace Problem335.LowerParameters

open MomentPairing

/-- 平衡划分中的路径均值所用的微分层和乘法层的数量
恰好等于配置中给定的数量。 -/
theorem configured_pathMean_eq {L : ℕ} (hn : 4 ≤ L + 1) :
    pathMean (balancedLayer hn)
      ((a (L + 1) : ℝ) / v (L + 1))
      ((b (L + 1) : ℝ) / u (L + 1)) =
    ((a (L + 1) : ℝ) / v (L + 1)) ^ k (L + 1) *
      (1 + (b (L + 1) : ℝ) / u (L + 1)) ^ m (L + 1) := by
  simp only [pathMean, balancedLayer_card_true, balancedLayer_card_false]
  rw [add_comm ((b (L + 1) : ℝ) / u (L + 1)) 1]

/-- 共同的一阶矩尺度等于路径数乘以路径均值。 -/
theorem rankMomentScale_eq_pathMean {L : ℕ} (hn : 4 ≤ L + 1) :
    rankMomentScale (L + 1) = ((L + 1 : ℕ) : ℝ) ^ L *
      pathMean (balancedLayer hn)
        ((a (L + 1) : ℝ) / v (L + 1))
        ((b (L + 1) : ℝ) / u (L + 1)) := by
  rw [configured_pathMean_eq]
  simp only [rankMomentScale, Nat.add_sub_cancel, mul_assoc]

/-- U 层修正和平衡字因子在指数中造成的损失至多为平方根尺度的十倍，
无须引入占用数上界估计的损失因子。 -/
theorem configured_word_loss_le_exp {n : ℕ} (hn : 16 ≤ n)
    (hbeta : beta n ≤ 2 / Real.sqrt (n : ℝ)) :
    (1 + beta n) ^ m n * Real.exp (8 * Real.sqrt (n : ℝ)) ≤
      Real.exp (10 * Real.sqrt (n : ℝ)) := by
  calc
    _ ≤ Real.exp (2 * Real.sqrt (n : ℝ)) *
        Real.exp (8 * Real.sqrt (n : ℝ)) :=
      mul_le_mul_of_nonneg_right (u_layer_correction_le_exp hn hbeta)
        (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- 重新整理实际的路径归一化表达式，其中包括
路径计数因子的平方。 -/
theorem configured_second_scale_identity {L : ℕ} (hn : 4 ≤ L + 1)
    (W : ℝ) :
    rankDimension (L + 1) *
        pathMean (balancedLayer hn)
          ((a (L + 1) : ℝ) / v (L + 1))
          ((b (L + 1) : ℝ) / u (L + 1)) ^ 2 *
        (((L + 1 : ℕ) : ℝ) ^ (2 * L) * W) =
      rankDimension (L + 1) * rankMomentScale (L + 1) ^ 2 * W := by
  rw [rankMomentScale_eq_pathMean hn, Nat.mul_comm 2 L, pow_mul]
  ring

/-- 将实际的迹估计归约到放宽后的路径估计时所用的最终数值结论。
源空间维数因子只出现一次。 -/
theorem configured_second_bound_of_path_bound {L : ℕ} (hn : 16 ≤ L + 1)
    (hbeta : beta (L + 1) ≤ 2 / Real.sqrt ((L + 1 : ℕ) : ℝ))
    (T : ℝ)
    (hT : T ≤ rankDimension (L + 1) *
      pathMean (balancedLayer (show 4 ≤ L + 1 by omega))
        ((a (L + 1) : ℝ) / v (L + 1))
        ((b (L + 1) : ℝ) / u (L + 1)) ^ 2 *
      ((1 + beta (L + 1)) ^ m (L + 1) *
        ((L + 1 : ℕ) : ℝ) ^ (2 * L) *
        Real.exp (8 * Real.sqrt ((L + 1 : ℕ) : ℝ)))) :
    T ≤ rankDimension (L + 1) * rankMomentScale (L + 1) ^ 2 *
      Real.exp (10 * Real.sqrt ((L + 1 : ℕ) : ℝ)) := by
  have hn4 : 4 ≤ L + 1 := by omega
  have hid := configured_second_scale_identity hn4
    ((1 + beta (L + 1)) ^ m (L + 1) *
      Real.exp (8 * Real.sqrt ((L + 1 : ℕ) : ℝ)))
  have hT' : T ≤ rankDimension (L + 1) * rankMomentScale (L + 1) ^ 2 *
      ((1 + beta (L + 1)) ^ m (L + 1) *
        Real.exp (8 * Real.sqrt ((L + 1 : ℕ) : ℝ))) := by
    rw [← hid]
    convert hT using 1; ring
  exact hT'.trans (mul_le_mul_of_nonneg_left
    (configured_word_loss_le_exp hn hbeta)
    (mul_nonneg (rankDimension_nonneg _) (sq_nonneg _)))

/-- 一个绝对阈值即可保证给定配置下二阶矩归一化的
所有数值前提成立。 -/
theorem exists_second_moment_parameter_cutoff :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      16 ≤ n ∧ beta n ≤ 2 / Real.sqrt (n : ℝ) ∧
        (1 + beta n) ^ m n * Real.exp (8 * Real.sqrt (n : ℝ)) ≤
          Real.exp (10 * Real.sqrt (n : ℝ)) := by
  obtain ⟨N, hN⟩ := eventually_q_beta_le_two_div_sqrt
  refine ⟨max N 16, ?_⟩
  intro n hn
  have hn16 : 16 ≤ n := (le_max_right _ _).trans hn
  have hb := (hN n ((le_max_left _ _).trans hn)).2
  exact ⟨hn16, hb, configured_word_loss_le_exp hn16 hb⟩

end Problem335.LowerParameters

end

end OAI
