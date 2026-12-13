module
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
public import Mathlib

import OAI.NumberTheory.Transcendence.Schanuel.Proof

public section

namespace OAI.NumberTheory.Transcendence

/-- ℚ 上完整的 Schanuel 下界，包括空元组的情形。 -/
theorem schanuel (n : ℕ) (z : Fin n → ℂ) (hz : LinearIndependent ℚ z) :
    (n : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      (Set.range z ∪ Set.range (Complex.exp ∘ z))) :=
  Schanuel.Conjecture.holds n z hz

end OAI.NumberTheory.Transcendence
