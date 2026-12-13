import OAI.Algebra.DepthFive.ImmPathShifts
import OAI.Algebra.DepthFive.Pairings
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

noncomputable section

namespace Problem335

/-- 固定端点的实际内部路径在某一层的坐标。 -/
def immInternalCoordinate (d : ℕ) (p : Fin d → Fin (d + 1))
    (t : Fin (d + 1)) : Fin (d + 1) × Fin (d + 1) :=
  (immInternalPathVertices d p t.castSucc, immInternalPathVertices d p t.succ)

/-- 四条实际 IMM 路径的移位相容，当且仅当它们的坐标
向量在每一层分别相容。 -/
theorem immInternalPath_shift_sub_eq_iff (d : ℕ) (side : Fin (d + 1) → Bool)
    (p q r s : Fin d → Fin (d + 1)) :
    occupationShift (fun e => side e.1) (immInternalPathEdges d p) -
        occupationShift (fun e => side e.1) (immInternalPathEdges d q) =
      occupationShift (fun e => side e.1) (immInternalPathEdges d r) -
        occupationShift (fun e => side e.1) (immInternalPathEdges d s) ↔
      ∀ t, Finsupp.single (immInternalCoordinate d p t) (1 : ℤ) -
          Finsupp.single (immInternalCoordinate d q t) 1 =
        Finsupp.single (immInternalCoordinate d r t) 1 -
          Finsupp.single (immInternalCoordinate d s t) 1 := by
  simp only [occupationShift_immInternalPathEdges]
  exact pathShift_sub_eq_iff _ (fun t => by cases side t <;> norm_num) _ _ _ _

/-- 实际 IMM 路径的常规配对与对角配对的精确分类。
所有坐标均相同的情形只归入常规配对。 -/
theorem immInternalPath_shift_sub_eq_iff_pairings (d : ℕ)
    (side : Fin (d + 1) → Bool) (p q r s : Fin d → Fin (d + 1)) :
    occupationShift (fun e => side e.1) (immInternalPathEdges d p) -
        occupationShift (fun e => side e.1) (immInternalPathEdges d q) =
      occupationShift (fun e => side e.1) (immInternalPathEdges d r) -
        occupationShift (fun e => side e.1) (immInternalPathEdges d s) ↔
      ∀ t,
        (immInternalCoordinate d p t = immInternalCoordinate d q t ∧
          immInternalCoordinate d r t = immInternalCoordinate d s t) ∨
        (immInternalCoordinate d p t = immInternalCoordinate d r t ∧
          immInternalCoordinate d q t = immInternalCoordinate d s t ∧
          immInternalCoordinate d p t ≠ immInternalCoordinate d q t) := by
  rw [immInternalPath_shift_sub_eq_iff]
  exact forall_congr' fun t => Pairings.coordinate_difference_eq_iff_exclusive _ _ _ _

end Problem335

end

end OAI
