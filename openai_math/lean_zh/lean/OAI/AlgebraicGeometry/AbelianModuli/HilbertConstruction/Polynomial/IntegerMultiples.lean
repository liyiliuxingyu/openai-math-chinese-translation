import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Polynomial.EventualGrid
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 整数倍 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Polynomial.IntegerMultiples

/-! 任意非零整数的各正整数倍处的值可以确定一个有理系数多项式，
也就确定了它在该等差数列之外的取值。 -/

theorem polynomial_eq_of_positive_integer_multiple_evals
    (P Q : Polynomial ℚ) (c : ℤ) (hc : c ≠ 0)
    (h : ∀ n : ℕ, 0 < n → P.eval ((c : ℚ) * (n : ℚ)) = Q.eval ((c : ℚ) * (n : ℚ))) :
    P = Q := by
  apply Polynomial.eq_of_infinite_eval_eq
  have hc' : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc
  have hi : Function.Injective (fun n : ℕ => (c : ℚ) * ((n + 1 : ℕ) : ℚ)) := by
    intro n m hnm
    exact Nat.add_right_cancel (Nat.cast_injective (mul_left_cancel₀ hc' hnm))
  refine (Set.infinite_range_of_injective hi).mono ?_
  rintro x ⟨n, rfl⟩
  exact h (n + 1) (Nat.succ_pos n)

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Polynomial.IntegerMultiples
