import Mathlib
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
open scoped Classical

namespace OAI
namespace Combinatorics
namespace Sunflower

universe u

/-- 由超过 `C ^ k` 个互异的 `k` 元集组成的集合族含有一朵 `r` 瓣向日葵。
先选定自然数底数，再选定集合的统一大小和底集的类型。 -/
theorem erdosRadoSunflower (r : ℕ) (hr : 3 ≤ r) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (k : ℕ) (α : Type u) (F : Finset (Finset α)),
      (∀ A ∈ F, A.card = k) → C ^ k < F.card →
      ∃ G ⊆ F, G.card = r ∧ ∃ K : Finset α,
        ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = K := by
  sorry

end Sunflower
end Combinatorics
end OAI
