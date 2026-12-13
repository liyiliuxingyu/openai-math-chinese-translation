module
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
public import OAI.NumberTheory.Transcendence.Proofs.HoffmanBasis

/-! # Hoffman 基及其自由生成元 -/

public section

local notation "ℚ̄" => algebraicClosure ℚ ℂ

namespace OAI.NumberTheory.Transcendence.MixedTate

theorem Hoffman.algebraicIndependent_pi_oddZeta :
    AlgebraicIndependent ℚ̄ (fun
      | (none : Option ℕ) => (Real.pi : ℂ)
      | some n => riemannZeta (2 * n + 3)) :=
  Hoffman.PiOddIndependent.assembled

theorem Hoffman.hoffman_basis : Hoffman.HoffmanBasisOver ℚ ∧ Hoffman.HoffmanBasisOver ℚ̄ :=
  Hoffman.HoffmanBasis.assembled

theorem Hoffman.hoffman_basis_rat : Hoffman.HoffmanBasisOver ℚ :=
  Hoffman.hoffman_basis.1

theorem Hoffman.hoffman_basis_alg : Hoffman.HoffmanBasisOver ℚ̄ :=
  Hoffman.hoffman_basis.2

theorem Hoffman.free_generators :
    Hoffman.FreeGeneratorsOver ℚ ∧ Hoffman.FreeGeneratorsOver ℚ̄ :=
  OAI.NumberTheory.Transcendence.MixedTate.Hoffman.FreeGenerators.assembled

theorem Hoffman.free_generators_rat : Hoffman.FreeGeneratorsOver ℚ :=
  Hoffman.free_generators.1

theorem Hoffman.free_generators_alg : Hoffman.FreeGeneratorsOver ℚ̄ :=
  Hoffman.free_generators.2

end OAI.NumberTheory.Transcendence.MixedTate
