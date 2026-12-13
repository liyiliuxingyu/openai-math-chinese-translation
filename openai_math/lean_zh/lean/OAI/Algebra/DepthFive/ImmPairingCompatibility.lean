import OAI.Algebra.DepthFive.ImmPathCompatibility
import OAI.Algebra.DepthFive.SecondMomentPairing
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

noncomputable section

namespace Problem335

/-- 为四条内部 IMM 路径补齐端点，得到固定端点的典范标号。 -/
theorem closePaths_immInternalPathVertices (d : ℕ)
    (p q r s : Fin d → Fin (d + 1)) (t : Fin (d + 2)) :
    Pairings.closePaths 0 (fun i => ⟨p i, q i, r i, s i⟩) t =
      (⟨immInternalPathVertices d p t, immInternalPathVertices d q t,
        immInternalPathVertices d r t, immInternalPathVertices d s t⟩ :
          Pairings.Labels (Fin (d + 1))) := by
  refine Fin.cases ?_ (fun i => ?_) t
  · rfl
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.succ_last, Pairings.closePaths_last, immInternalPathVertices_end]
      rfl
    · simp [Pairings.closePaths, immInternalPathVertices]

/-- 松弛配对和中使用的层标号就是四条 IMM 路径的实际坐标。 -/
theorem layerLabels_immInternalCoordinate (d : ℕ)
    (p q r s : Fin d → Fin (d + 1)) (t : Fin (d + 1)) :
    MomentPairing.layerLabels 0 (fun i => ⟨p i, q i, r i, s i⟩) t =
      (⟨immInternalCoordinate d p t, immInternalCoordinate d q t,
        immInternalCoordinate d r t, immInternalCoordinate d s t⟩ :
          Pairings.Labels (Fin (d + 1) × Fin (d + 1))) := by
  simp only [MomentPairing.layerLabels, closePaths_immInternalPathVertices]
  rfl

/-- 实际的四路径移位约束恰好等价于从精确配对和过渡到松弛配对和的
加权不等式中使用的相容性谓词。 -/
theorem immInternalPath_shift_sub_eq_iff_compatible (d : ℕ)
    (side : Fin (d + 1) → Bool) (p q r s : Fin d → Fin (d + 1)) :
    occupationShift (fun e => side e.1) (immInternalPathEdges d p) -
        occupationShift (fun e => side e.1) (immInternalPathEdges d q) =
      occupationShift (fun e => side e.1) (immInternalPathEdges d r) -
        occupationShift (fun e => side e.1) (immInternalPathEdges d s) ↔
      MomentPairing.Compatible 0 (fun i => ⟨p i, q i, r i, s i⟩) := by
  rw [immInternalPath_shift_sub_eq_iff]
  simp only [MomentPairing.Compatible, layerLabels_immInternalCoordinate]

end Problem335

end

end OAI
