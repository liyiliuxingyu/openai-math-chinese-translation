import OAI.Combinatorics.ExpectationThreshold.RoundingMain
import OAI.Combinatorics.ExpectationThreshold.ThresholdAttainment
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

/-!
# 整数期望阈值与分数期望阈值

在预算为二分之一时，分数阈值确实可以达到。将达到该阈值的覆盖
取整，即可在该阈值除以 `25 * 512^4` 所得的参数处得到整数覆盖，
预算仍为二分之一，且无须限制支撑集的大小。
-/

namespace TalagrandThreshold

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Talagrand 的阈值比较定理，带有显式常数 `25 * 512^4`。
系数 25 是整数因子，两个可行集的预算均为二分之一。
分数覆盖的定义域包括底集的所有子集。 -/
theorem talagrand_expectation_threshold_equivalence [Nonempty α]
    (F : Family α) (_hF : F.Nonempty) (hproper : F ≠ Finset.univ)
    (hIncreasing : Increasing F) :
    qf F ≤ ((25 : ℝ) * (512 : ℝ) ^ 4) * q F := by
  have hempty : (∅ : Finset α) ∉ F := hIncreasing.empty_not_mem hproper
  have hqf0 : 0 ≤ qf F := qf_nonneg F hempty
  have hqf1 : qf F ≤ 1 := qf_le_one F hempty
  have hsmall : Small (qf F / ((25 : ℝ) * (512 : ℝ) ^ 4)) F :=
    fractionalSmall_rounding F hqf0 hqf1 (fractionalSmall_qf F hempty)
  have hscaled0 : 0 ≤ qf F / ((25 : ℝ) * (512 : ℝ) ^ 4) :=
    div_nonneg hqf0 rounding_constant_pos.le
  have hscaled1 : qf F / ((25 : ℝ) * (512 : ℝ) ^ 4) ≤ 1 :=
    (div_le_one rounding_constant_pos).mpr
      (hqf1.trans (by norm_num : (1 : ℝ) ≤ (25 : ℝ) * (512 : ℝ) ^ 4))
  have hle := le_q_of_small hscaled0 hscaled1 hsmall
  calc
    qf F ≤ q F * ((25 : ℝ) * (512 : ℝ) ^ 4) :=
      (div_le_iff₀ rounding_constant_pos).mp hle
    _ = ((25 : ℝ) * (512 : ℝ) ^ 4) * q F := mul_comm _ _

end TalagrandThreshold

end OAI
