import OAI.Algebra.DepthFive.ImmOperatorPaths
import OAI.Algebra.DepthFive.FockPaths
import OAI.Algebra.DepthFive.PathShifts
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

noncomputable section
open scoped BigOperators

namespace Problem335

/-- 实际 IMM 边列表的产生和湮灭操作的带符号移位，恰好
等于分层顶点路径的移位。 -/
theorem occupationShift_immInternalPathEdges (d : ℕ) (side : Fin (d + 1) → Bool)
    (p : Fin d → Fin (d + 1)) :
    occupationShift (fun e => side e.1) (immInternalPathEdges d p) =
      pathShift (fun t => if side t then (-1 : ℤ) else 1)
        (immInternalPathVertices d p) := by
  simp only [occupationShift, immInternalPathEdges, List.map_ofFn,
    List.sum_ofFn, Function.comp_def, pathShift,
    immInternalPathVertices_castSucc, immInternalPathVertices_succ]

/-- 不同 IMM 路径具有不同的带符号占据数移位。 -/
theorem occupationShift_immInternalPathEdges_injective (d : ℕ)
    (side : Fin (d + 1) → Bool) :
    Function.Injective (fun p : Fin d → Fin (d + 1) =>
      occupationShift (fun e => side e.1) (immInternalPathEdges d p)) := by
  intro p q hpq
  dsimp only at hpq
  rw [occupationShift_immInternalPathEdges, occupationShift_immInternalPathEdges] at hpq
  apply immInternalPathVertices_injective d
  apply pathShift_injective (Nat.succ_pos d) _ (fun t => ?_) hpq
  cases side t <;> norm_num

/-- 归一化 IMM 的非零路径作用在自然数占据向量处不可能发生碰撞。 -/
theorem immInternalPath_target_injective_of_amplitudes_ne_zero (d : ℕ)
    (side : Fin (d + 1) → Bool)
    (M : (Fin (d + 1) × Fin (d + 1) × Fin (d + 1)) →₀ ℕ)
    (p q : Fin d → Fin (d + 1))
    (hp : ((immInternalPathEdges d p).map
      (occupationAmplitude (fun e => side e.1) M)).prod ≠ 0)
    (hq : ((immInternalPathEdges d q).map
      (occupationAmplitude (fun e => side e.1) M)).prod ≠ 0)
    (heq : pathOccupation (fun e => side e.1) (immInternalPathEdges d p) M =
      pathOccupation (fun e => side e.1) (immInternalPathEdges d q) M) : p = q := by
  apply occupationShift_immInternalPathEdges_injective d side
  apply add_left_cancel (a := signedOccupation M)
  rw [← signedOccupation_path_of_amplitude_ne_zero _ _
      (immInternalPathEdges_nodup d p) M hp,
    ← signedOccupation_path_of_amplitude_ne_zero _ _
      (immInternalPathEdges_nodup d q) M hq, heq]

/-- 实际 IMM 路径的一阶迹展开所用的碰撞时贡献为零的假设。 -/
theorem immInternalPath_collision_zero (d : ℕ) (side : Fin (d + 1) → Bool)
    (M : (Fin (d + 1) × Fin (d + 1) × Fin (d + 1)) →₀ ℕ)
    (p q : Fin d → Fin (d + 1)) (hpq : p ≠ q)
    (heq : pathOccupation (fun e => side e.1) (immInternalPathEdges d p) M =
      pathOccupation (fun e => side e.1) (immInternalPathEdges d q) M) :
    ((immInternalPathEdges d p).map (occupationAmplitude (fun e => side e.1) M)).prod *
      ((immInternalPathEdges d q).map (occupationAmplitude (fun e => side e.1) M)).prod = 0 := by
  by_cases hp : ((immInternalPathEdges d p).map
      (occupationAmplitude (fun e => side e.1) M)).prod = 0
  · simp [hp]
  by_cases hq : ((immInternalPathEdges d q).map
      (occupationAmplitude (fun e => side e.1) M)).prod = 0
  · simp [hq]
  exact (hpq (immInternalPath_target_injective_of_amplitudes_ne_zero d side M p q hp hq heq)).elim

end Problem335

end

end OAI
