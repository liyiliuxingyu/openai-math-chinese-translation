import OAI.LinearAlgebra.FiniteFourier.BatchedUpper
import OAI.LinearAlgebra.FiniteFourier.BatchedBoundedOrders
import OAI.LinearAlgebra.FiniteFourier.BatchedProjectedList
import OAI.LinearAlgebra.FiniteFourier.BatchedQuotient
import OAI.LinearAlgebra.FiniteFourier.BatchedTimeShift
import OAI.LinearAlgebra.FiniteFourier.BatchedLargeOrders
import OAI.LinearAlgebra.FiniteFourier.RadialPlaneLaws
import OAI.LinearAlgebra.SpectralBooks.EveryField
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 论文 *批量傅里叶变换与线性网络的几何* 的定理 1.1

当阶数较大时，延迟膨胀将一个联合边界点转化为重复排列的输入输出列表，
整个列表共用一个秩上限和一个支集大小上限。
若状态数过小，代数闭包上的谱平面便排除了这样的列表。
其余阶数的情形则用两个子式的论证处理。
截断阈值在选取域、阶数或批量大小之前就已固定。
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

universe u v

/-- 联合几何边界上的下界估计。各项上限针对整个
`Jn` 行 `Jn` 列的数组。非对角块中的元素也计入同一个支集大小上限。 -/
def RobustBatchFourierLower : Prop :=
  ∃ c β η : ℝ, 0 < c ∧ 0 < β ∧ 0 < η ∧
    ∀ {J n : ℕ} (K : Type v) [Field K] (B : Fin J → FourierBlock.{u,v} K n),
      1 ≤ J → 2 ≤ n → ∀ S : ℕ,
      let h : ℝ := J * (n : ℝ)
      let l := Real.sqrt (Real.logb 2 n)
      JointErrorBorderAtMost (batchMatrix B) S (β * h) (η * h * (2 : ℝ) ^ (l / 8)) →
      c * h * l ≤ S

/-- 联合鲁棒性命题，含精确无环电路的上界和下界估计。 -/
def BatchedFourierComplexityTheorem : Prop :=
  ∃ c β η : ℝ, 0 < c ∧ 0 < β ∧ 0 < η ∧ ∀ ε : ℝ, 0 < ε → ∃ C > (0 : ℝ),
    ∀ {J n : ℕ} (K : Type v) [Field K] (B : Fin J → FourierBlock.{u,v} K n),
      1 ≤ J → 2 ≤ n →
      let h : ℝ := J * (n : ℝ)
      let l := Real.sqrt (Real.logb (2 : ℕ) n)
      let T := batchMatrix B
      (c * h * l ≤ complexity T ∧
        (complexity T : ℝ) ≤
          C * h * (1 + Real.logb (2 : ℕ) n) ^ ((1 : ℝ) / (2 : ℕ) + ε)) ∧
      ∀ S : ℕ, JointErrorBorderAtMost T S (β * h) (η * h * (↑(2 : ℕ) : ℝ) ^ (l / (8 : ℕ))) →
        c * h * l ≤ S

/-- 把联合误差特化为零，就得到精确情形的下界估计。 -/
theorem batchedFourierComplexity_of_robustLower (lower : RobustBatchFourierLower.{u,v}) :
    BatchedFourierComplexityTheorem.{u,v} := by
  obtain ⟨c, β, η, hc, hβ, hη, lower⟩ := lower
  refine ⟨c, β, η, hc, hβ, hη, fun ε hε => ?_⟩
  obtain ⟨C, hC, upper⟩ := batchFourier_upper.{u,v} hε
  refine ⟨C, hC, ?_⟩
  intro J n K _ B hJ hn
  have robust := lower K B hJ hn
  refine ⟨⟨robust _ ?_, upper K B hn⟩, robust⟩
  exact (realizableAtMost_complexity _).geometricBorder.jointError (by positivity) (by positivity)

/-- 对固定阈值以上的阶数成立的一致稳健界可推广到所有阶数。
合并两段范围时，误差比例和下界中的常数均可调小。 -/
theorem batchedFourierComplexity_of_largeOrders {N : ℕ} (hN : 2 ≤ N)
    {c β η : ℝ} (hc : 0 < c) (hβ : 0 < β) (hη : 0 < η)
    (large : ∀ {J n : ℕ} (K : Type v) [Field K] (B : Fin J → FourierBlock.{u,v} K n),
      1 ≤ J → N ≤ n → ∀ S : ℕ,
      let h : ℝ := J * (n : ℝ)
      let l := Real.sqrt (Real.logb 2 n)
      JointErrorBorderAtMost (batchMatrix B) S (β * h) (η * h * (2 : ℝ) ^ (l / 8)) →
        c * h * l ≤ S) : BatchedFourierComplexityTheorem.{u,v} := by
  apply batchedFourierComplexity_of_robustLower
  obtain ⟨c₀, β₀, η₀, hc₀, hβ₀, hη₀, small⟩ := batchFourier_bounded_orders.{u,v} N hN
  refine ⟨min c c₀, min β β₀, min η η₀, lt_min hc hc₀, lt_min hβ hβ₀, lt_min hη hη₀, ?_⟩
  intro J n K _ B hJ hn S
  dsimp only
  intro h
  by_cases hcut : N ≤ n
  · apply le_trans _ (large K B hJ hcut S (h.mono ?_ ?_))
    all_goals (gcongr; exact min_le_left ..)
  · apply le_trans _ (small K B hn (le_of_not_ge hcut) S (h.mono ?_ ?_))
    all_goals (gcongr; exact min_le_right ..)

/-- 即使两个误差上限均为零，每个正则二输入反馈实现
也都是一个联合边界点。 -/
theorem FeedbackAtMost.jointError {I O K : Type*} [Field K] [Fintype I] [Fintype O]
    {M : Matrix O I K} {S : ℕ} (h : FeedbackAtMost M S) {r t : ℝ}
    (hr : 0 ≤ r) (ht : 0 ≤ t) : JointErrorBorderAtMost M S r t :=
  h.geometricBorder.jointError hr ht

/-- 定理 1.1。同一个正的下界常数和同一组误差比例
适用于所有容许域、群阶、批量大小和变换方向。 -/
theorem batchedFourierComplexity : BatchedFourierComplexityTheorem.{u,v} := by
  obtain ⟨N, hN, hcut⟩ := exists_batch_large_cutoff
  have hb : 0 < batchRankFraction := by unfold batchRankFraction; positivity
  apply batchedFourierComplexity_of_largeOrders hN
    (show 0 < batchRankFraction / 128 by positivity) hb (by norm_num : (0 : ℝ) < 1 / 4)
  intro J n K _ B hJ hn S
  obtain ⟨P, hP⟩ := OAI.LinearAlgebra.SpectralBooks.matrix_spectral_plane (AlgebraicClosure K)
  exact large_batch_lower (tangentPlane P) (tangentPlane_fourierPlaneLaws P hP)
    B hJ (hN.trans hn) (hcut n hn) S

end FiniteFourier
end LinearAlgebra
end OAI
