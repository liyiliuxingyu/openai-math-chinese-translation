import OAI.Geometry.Convex.GeneralMahler.Main
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

noncomputable section

open Set MeasureTheory

namespace GeneralMahler

/-- 使中心遍历凸体内部所得的体积乘积的最小值。 -/
def volumeProduct {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sInf ((fun z => (volume K).toReal * (volume (polarAt K z)).toReal) ''
    interior K)

/-- 一般情形下的最佳 Mahler 不等式，取等当且仅当凸体为单纯形。 -/
theorem general_mahler {n : ℕ} (hn : 1 ≤ n)
    (K : Set (EuclideanSpace ℝ (Fin n)))
    (hcompact : IsCompact K) (hconvex : Convex ℝ K)
    (hinterior : (interior K).Nonempty) :
    ((n : ℝ) + 1) ^ (n + 1) / (Nat.factorial n : ℝ) ^ 2 ≤ volumeProduct K ∧
      (volumeProduct K = ((n : ℝ) + 1) ^ (n + 1) / (Nat.factorial n : ℝ) ^ 2 ↔
        ∃ vertices : Fin (n + 1) → EuclideanSpace ℝ (Fin n),
          AffineIndependent ℝ vertices ∧ K = convexHull ℝ (range vertices)) := by
  let D := ofSet K hcompact hconvex hinterior
  have h := (general_geometric hn K hcompact hconvex hinterior).2.2.2.2
  change ((n : ℝ) + 1) ^ (n + 1) / (Nat.factorial n : ℝ) ^ 2 ≤ D.P ∧
    (D.P = ((n : ℝ) + 1) ^ (n + 1) / (Nat.factorial n : ℝ) ^ 2 ↔
      ∃ vertices : Fin (n + 1) → EuclideanSpace ℝ (Fin n),
        AffineIndependent ℝ vertices ∧ K = convexHull ℝ (range vertices)) at h
  have hInf : D.P = volumeProduct K := D.product_inf
  rw [hInf] at h
  exact h

end GeneralMahler

end

end OAI
