import OAI.Combinatorics.BinaryEdit.FiniteSourceFamily
import OAI.Combinatorics.BinaryEdit.FixedLengthBinaryConversion
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

namespace TreeEdit

open BinaryLower

/-- 引言中的 `thm:binary`。对每个充分大的长度上界，利用有限树族
和二次分组码，构造出作为见证的等长二进制串。 -/
theorem binary_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      ∃ n : ℕ, 1 ≤ n ∧ n ≤ d ∧
        ∃ W : Finset (Word Bool n), 2 ≤ W.card ∧
          growth c d ≤ binarySetDistortion W := by
  apply binary_lower_bound_of_finite_source_family ?_ exists_finite_source_family
  obtain ⟨M₀, hcode⟩ := fixed_length_binary_conversion.{0}
  refine ⟨M₀, ?_⟩
  intro M hM Γ inst hΓ1 hΓM
  obtain ⟨c, _, hc⟩ := hcode M hM Γ hΓ1 hΓM
  exact ⟨c, fun x y => (hc x y).1⟩

end TreeEdit

end OAI
