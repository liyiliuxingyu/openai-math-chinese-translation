module
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
public import Mathlib

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate

-- 采用与证明中相同的复数赋范域实例。
attribute [-instance] instCommCStarAlgebraComplex

local notation "ℚ̄" => algebraicClosure ℚ ℂ

/-- 若代数数的复对数在有理数域上线性无关，则它们代数无关。 -/
theorem algebraicIndependent_logarithms.{u} :
    ∀ (ι : Type u) (ℓ : ι → ℂ), (∀ i, Complex.exp (ℓ i) ∈ ℚ̄) →
      LinearIndependent ℚ ℓ → AlgebraicIndependent ℚ̄ ℓ := by
  sorry

/-- π 与所有素数的实对数合在一起代数无关。 -/
theorem algebraicIndependent_pi_primeLogs :
    AlgebraicIndependent ℚ̄ (fun i : Option Nat.Primes =>
      Option.elim i (Real.pi : ℂ) (fun p => ↑(Real.log (p.val : ℝ)))) := by
  sorry

end OAI.NumberTheory.Transcendence.MixedTate
