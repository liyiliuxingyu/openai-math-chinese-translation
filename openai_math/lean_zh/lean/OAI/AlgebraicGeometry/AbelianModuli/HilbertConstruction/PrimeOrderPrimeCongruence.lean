import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.PrimeOrderCongruenceInflation
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.CoprimeFiniteOrderCongruence
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 素数阶元素的素数幂同余 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.PrimeOrderPrimeCongruence

noncomputable section

/-! 若一个素数阶元素满足模某素数的充分高次幂的同余，则它满足模该素数的一切幂的同余，即便这两个素数相等也成立。 -/

universe u

variable {R : Type u} [Ring R] [IsAddTorsionFree R]

theorem primeOrder_primeCongruence_allPowers (u : R) (p q r : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hr : 0 < r) (hsize : r + 2 ≤ r * q) (hu : u ^ p = 1)
    (h : ∃ x : R, (q ^ r) • x = u - 1) (k : ℕ) :
    ∃ y : R, (q ^ k) • y = u - 1 := by
  by_cases he : p = q
  · subst p
    exact PrimeOrderCongruenceInflation.primeOrder_congruence_allPowers u q r hq hr hsize hu h k
  · have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr he
    have hd : q ∣ q ^ r := by
      simpa only [pow_one] using pow_dvd_pow q (Nat.succ_le_of_lt hr)
    obtain ⟨x, hx⟩ := h
    have hqcong : ∃ y : R, q • y = u - 1 := by
      refine ⟨(q ^ r / q) • x, ?_⟩
      rw [← mul_smul, Nat.mul_div_cancel' hd]
      exact hx
    exact CoprimeFiniteOrderCongruence.coprime_finiteOrder_congruence_allPowers u q p hq.ne_zero hcop hu hqcong k

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.PrimeOrderPrimeCongruence
