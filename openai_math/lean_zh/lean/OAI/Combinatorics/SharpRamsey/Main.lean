import Mathlib
import OAI.Combinatorics.SharpRamsey.Construction.PrimeConstruction
import OAI.Combinatorics.SharpRamsey.Bounds.FromConstruction
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

/-! 固定非对角拉姆齐数的最优对数指数。 -/

section
namespace SharpLogRamsey

theorem main (s : ℕ) (hs : 6 ≤ s) : MainBounds s ∧ MainLimit s :=
  main_of_primeConstruction s hs (LowerTransfer.prime_construction (s-1) (by omega))
end SharpLogRamsey

end

end OAI
