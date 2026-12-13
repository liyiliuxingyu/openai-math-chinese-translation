import OAI.Analysis.Mahler.HomogeneousEndpoint
import OAI.Analysis.Mahler.HomogeneousMassAssembly
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

noncomputable section
open Set MeasureTheory
namespace SymmetricMahler

/-- 任意正维数下的对称 Mahler 不等式，
体积取通常的勒贝格测度，极体按坐标配对定义。 -/
theorem symmetric_mahler {n : ℕ} (hn : 1 ≤ n)
    {K : Set (Fin n → ℝ)} (hK : IsCompact K) (hconv : Convex ℝ K)
    (hsym : ∀ x ∈ K, -x ∈ K) (hint : (interior K).Nonempty) :
    (4:ℝ)^n/(Nat.factorial n:ℝ) ≤
      (volume K).toReal*(volume (coordinatePolar K)).toReal := by
  cases n with
  | zero => omega
  | succ k =>
    apply symmetric_mahler_from_special_homogeneous_values k _ hK hconv hsym hint
    intro N A hA m hm
    exact (euclideanSpecial_massHypotheses A (by omega) hA hm).homogeneousSphereFlux_value

end SymmetricMahler

end

end OAI
