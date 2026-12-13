import OAI.Algebra.DepthFive.PairingWeights
import OAI.Algebra.DepthFive.ScheduleWeightBridge
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

noncomputable section
open scoped BigOperators

namespace Problem335.Pairings

/-- 路径的实际端点与调度中的内部端点一致。 -/
theorem internalEndpointSet_eq_internalEnds {L : ℕ} (t : Fin (L + 1)) :
    internalEndpointSet t = BalancedSchedule.internalEnds t := by
  ext v
  simp [internalEndpointSet, BalancedSchedule.internalEnds, Fin.ext_iff]

/-- 加权松弛路径计数中常规端点指数的布尔字表示，
采用典范调度的重合集。 -/
theorem normalEndpointCount_eq_nnInternalEnds_card {L : ℕ}
    (w : Fin (L + 1) → Bool) (t : Fin (L + 1)) :
    normalEndpointCount (fun i => boolKindEquiv (w i)) (internalEndpointSet t) =
      (BalancedSchedule.nnInternalEnds w t).card := by
  have hbool (b : Bool) : boolKindEquiv b = .normal ↔ b = false := by
    cases b <;> simp
  unfold normalEndpointCount BalancedSchedule.nnInternalEnds
  rw [internalEndpointSet_eq_internalEnds]
  congr 1
  apply Finset.filter_congr
  intro v hv
  simp only [hbool]
  rfl

/-- 在常规层，松弛路径的指数恰为典范图上布尔字中
取值为 false 的邻点个数。 -/
theorem normalEndpointCount_eq_falseNeighbors_card {L : ℕ}
    (w : Fin (L + 1) → Bool) (t : Fin (L + 1)) (ht : w t = false) :
    normalEndpointCount (fun i => boolKindEquiv (w i)) (internalEndpointSet t) =
      (IsolatedWeight.falseNeighbors BalancedSchedule.adjacent w t).card := by
  rw [normalEndpointCount_eq_nnInternalEnds_card]
  exact (BalancedSchedule.falseNeighbors_card_eq_nnInternalEnds_card w t ht).symm

/-- 用实际松弛路径平均定理给出的指数表示
整个字的修正项。 -/
theorem correction_eq_normalEndpointCount_product {L : ℕ}
    (V : Finset (Fin (L + 1))) (w : Fin (L + 1) → Bool) (A x : ℝ) :
    IsolatedWeight.correction V BalancedSchedule.adjacent A x w =
      ∏ t ∈ V.filter (fun t => w t = false),
        (1 + A * x ^ normalEndpointCount (fun i => boolKindEquiv (w i))
          (internalEndpointSet t)) := by
  rw [BalancedSchedule.correction_eq_nnInternalEnds_product]
  simp_rw [normalEndpointCount_eq_nnInternalEnds_card]

end Problem335.Pairings

end

end OAI
