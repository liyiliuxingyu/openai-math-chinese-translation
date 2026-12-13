module
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
public import Mathlib
public import OAI.NumberTheory.Transcendence.MixedTate.FourSpec
import OAI.NumberTheory.Transcendence.Proofs.JointPeriods
import OAI.NumberTheory.Transcendence.Shared.PrimeLogs

/-! # 有理数域和代数数域上的四指数命题 -/

public section

namespace OAI.NumberTheory.Transcendence.Exponential

local notation "ℚ̄" => algebraicClosure ℚ ℂ

/-- 四指数定理及其带代数数系数的对数形式。 -/
theorem four_exponentials :
    (∀ x y : Fin 2 → ℂ, LinearIndependent ℚ x → LinearIndependent ℚ y →
      ∃ i j, Transcendental ℚ (Complex.exp (x i * y j))) ∧
    (∀ x y : Fin 2 → ℂ, LinearIndependent ℚ̄ x → LinearIndependent ℚ̄ y →
      ∃ i j, x i * y j ∉ Submodule.span ℚ̄ (insert 1 {z | Complex.exp z ∈ ℚ̄})) :=
  MixedTate.FourExponentials.assembled

/-- 四指数猜想的代数系数对数形式。 -/
theorem four_exponentials_logarithm (x y : Fin 2 → ℂ)
    (hx : LinearIndependent ℚ̄ x) (hy : LinearIndependent ℚ̄ y) :
    ∃ i j, x i * y j ∉ Submodule.span ℚ̄ (insert 1 {z | Complex.exp z ∈ ℚ̄}) :=
  four_exponentials.2 x y hx hy

/-- ℚ 上的四指数猜想。 -/
theorem four_exponentials_conjecture (x : Fin 2 → ℂ) (y : Fin 2 → ℂ)
    (h1 : LinearIndependent ℚ x) (h2 : LinearIndependent ℚ y) :
    ∃ i j : Fin 2, Transcendental ℚ (Complex.exp (x i * y j)) :=
  four_exponentials.1 x y h1 h2

/-- 若 `t` 是无理数，则 `2 ^ t` 和 `3 ^ t` 中至少有一个是超越数。 -/
theorem two_pow_three_pow_transcendental (t : ℝ) (h : Irrational t) :
    Transcendental ℚ (2 ^ t : ℝ) ∨ Transcendental ℚ (3 ^ t : ℝ) := by
  let p : Fin 2 → Nat.Primes := ![⟨2, Nat.prime_two⟩, ⟨3, Nat.prime_three⟩]
  have hp : Function.Injective p := by
    intro i j hij
    have he := congrArg Subtype.val hij
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [p] at he
  have hx : LinearIndependent ℚ (primeLog ∘ p) :=
    linearIndependent_tatePeriod_primeLog.comp (some ∘ p) (Option.some_injective _ |>.comp hp)
  have hy : LinearIndependent ℚ ![(t : ℂ), 1] := by
    refine linearIndependent_fin2.mpr ⟨one_ne_zero, ?_⟩
    intro q hq
    change q • (1 : ℂ) = (t : ℂ) at hq
    apply h
    refine ⟨q, Complex.ofReal_injective ?_⟩
    simpa [Rat.smul_def] using hq
  obtain ⟨i, j, hij⟩ := four_exponentials_conjecture _ _ hx hy
  fin_cases j
  · change Transcendental ℚ (Complex.exp (primeLog (p i) * (t : ℂ))) at hij
    have ht : Transcendental ℚ (((p i).val : ℝ) ^ t) := by
      apply (transcendental_algebraMap_iff (algebraMap ℝ ℂ).injective).mp
      change Transcendental ℚ ((((p i).val : ℝ) ^ t : ℝ) : ℂ)
      rw [Real.rpow_def_of_pos (by exact_mod_cast (p i).prop.pos), Complex.ofReal_exp,
        Complex.ofReal_mul]
      exact hij
    fin_cases i
    · left
      simpa [p] using ht
    · right
      simpa [p] using ht
  · change Transcendental ℚ (Complex.exp (primeLog (p i) * 1)) at hij
    rw [mul_one, exp_primeLog] at hij
    exact (hij (isAlgebraic_natCast _)).elim

end OAI.NumberTheory.Transcendence.Exponential
