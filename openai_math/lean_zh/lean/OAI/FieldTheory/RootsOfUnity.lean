module
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Data.ZMod.Basic

/-!
# 幂相等的两个根的比较

两个非零复数若有相同的 n 次幂，则它们的比是某个
本原 n 次单位根的幂。
-/

public noncomputable section
namespace OAI.FieldTheory
open Classical

/-- 若存在使 `x` 乘以 `ζ` 的某次幂后等于 `y` 的指数，则取这样的一个指数。 -/
def rootOffset (N : ℕ) (ζ x y : ℂ) : ZMod N :=
  if x = y then 0 else epsilon fun d : ZMod N => y = ζ ^ d.val * x

lemma rootOffset_self (N : ℕ) (ζ x : ℂ) : rootOffset N ζ x x = 0 := by
  simp [rootOffset]

lemma eq_rootOffset_pow_mul {N : ℕ} [NeZero N] {ζ x y : ℂ}
    (hζ : IsPrimitiveRoot ζ N) (hx : x ≠ 0) (he : x ^ N = y ^ N) :
    y = ζ ^ (rootOffset N ζ x y).val * x := by
  by_cases h : x = y
  · subst y; rw [rootOffset_self]; simp
  have ratio : (y / x) ^ N = 1 := by
    rw [div_pow, ← he, div_self (pow_ne_zero _ hx)]
  obtain ⟨i, hi, he⟩ := hζ.eq_pow_of_pow_eq_one ratio
  have ex : ∃ d : ZMod N, y = ζ ^ d.val * x :=
    ⟨i, by rw [ZMod.val_natCast_of_lt hi, he, div_mul_cancel₀ _ hx]⟩
  rw [rootOffset, ite_eq_right h]
  exact epsilon_spec ex

end OAI.FieldTheory
