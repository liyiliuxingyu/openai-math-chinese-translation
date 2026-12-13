import OAI.Analysis.MutuallyUnbiased.Bases.ThreeBases
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

/-! 由二维和三维酉矩阵显式构造相互无偏基。 -/

namespace MUB3Supporting

theorem three_mutually_unbiased_bases :
    ∃ B : Fin 3 → OrthonormalBasis (Fin 6) ℂ (EuclideanSpace ℂ (Fin 6)),
      ∀ r s : Fin 3, r ≠ s → ∀ i j : Fin 6,
        Complex.normSq (inner ℂ (B r i) (B s j)) = (1 : ℝ) / 6 := by
  simpa only [MUB6.Attainable, MUB6.IsMUBFamily] using
    MUB6.three_mutually_unbiased_bases

end MUB3Supporting

end OAI
