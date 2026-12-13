import OAI.Algebra.DepthFive.MixedOperator
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

/-! 微分与乘法代入保持加权次数。 -/

noncomputable section

namespace Problem335

open MvPolynomial

variable {K σ M : Type*} [CommSemiring K] [AddCommGroup M]

/-- 偏微分使次数减少相应变量的权重。使用权重群可
避免在零次处人为截断。 -/
theorem pderiv_isWeightedHomogeneous {w : σ → M} {p : MvPolynomial σ K}
    {a : M} (hp : p.IsWeightedHomogeneous w a) (i : σ) :
    (pderiv i p).IsWeightedHomogeneous w (a - w i) := by
  intro d hd
  have hc : p.coeff (d + Finsupp.single i 1) ≠ 0 := by
    intro h
    apply hd
    rw [coeff_pderiv, h, zero_mul]
  have hw := hp hc
  rw [map_add, Finsupp.weight_single, one_nsmul] at hw
  exact eq_sub_iff_add_eq.mpr hw

/-- 赋予算子变量的加权次数偏移量。微分的权重
为负，乘法的权重为正。 -/
def operatorWeight (isV : σ → Bool) (w : σ → M) (i : σ) : M :=
  if isV i then -w i else w i

theorem variableOperator_isWeightedHomogeneous (isV : σ → Bool) {w : σ → M}
    {p : MvPolynomial σ K} {a : M} (hp : p.IsWeightedHomogeneous w a) (i : σ) :
    (variableOperator isV i p).IsWeightedHomogeneous w (a + operatorWeight isV w i) := by
  cases hi : isV i
  · simpa [variableOperator, operatorWeight, hi, add_comm] using
      (isWeightedHomogeneous_X (R := K) w i).mul hp
  · simpa [variableOperator, operatorWeight, hi, sub_eq_add_neg] using
      pderiv_isWeightedHomogeneous hp i

/-- 变量的幂使次数偏移相应的倍数。 -/
theorem mixedOperator_X_pow_isWeightedHomogeneous (isV : σ → Bool) (w : σ → M)
    (i : σ) (r : ℕ) {p : MvPolynomial σ K} {a : M}
    (hp : p.IsWeightedHomogeneous w a) :
    (mixedOperator isV (X i ^ r) p).IsWeightedHomogeneous w
      (a + r • operatorWeight isV w i) := by
  induction r with
  | zero => simpa using hp
  | succ r ih =>
    rw [pow_succ', mixedOperator_mul_apply, mixedOperator_X]
    simpa [succ_nsmul, add_assoc, add_comm, add_left_comm] using
      variableOperator_isWeightedHomogeneous isV ih i

/-- 单项式算子对加权次数的偏移量等于各变量偏移量之和。 -/
theorem mixedOperator_monomial_one_isWeightedHomogeneous (isV : σ → Bool) (w : σ → M)
    (d : σ →₀ ℕ) {p : MvPolynomial σ K} {a : M}
    (hp : p.IsWeightedHomogeneous w a) :
    (mixedOperator isV (monomial d 1) p).IsWeightedHomogeneous w
      (a + Finsupp.weight (operatorWeight isV w) d) := by
  induction d using Finsupp.induction_linear generalizing p a with
  | zero => simpa using hp
  | add d e hd he =>
    rw [show monomial (d + e) (1 : K) = monomial d 1 * monomial e 1 by
      rw [monomial_mul_monomial, one_mul]]
    rw [mixedOperator_mul_apply]
    simpa [map_add, add_assoc, add_comm, add_left_comm] using hd (he hp)
  | single i r =>
    rw [← X_pow_eq_monomial]
    simpa [Finsupp.weight_single] using
      mixedOperator_X_pow_isWeightedHomogeneous isV w i r hp

/-- 完整的混合算子将齐次输入映到的次数，等于原次数
加上定义该算子的多项式的带符号齐次次数。 -/
theorem mixedOperator_isWeightedHomogeneous (isV : σ → Bool) (w : σ → M)
    {q p : MvPolynomial σ K} {d a : M}
    (hq : q.IsWeightedHomogeneous (operatorWeight isV w) d)
    (hp : p.IsWeightedHomogeneous w a) :
    (mixedOperator isV q p).IsWeightedHomogeneous w (a + d) := by
  induction hq using IsWeightedHomogeneous.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]; exact isWeightedHomogeneous_zero _ _ _
  | add q r hq hr iq ir =>
    simpa only [map_add, LinearMap.add_apply] using iq.add ir
  | monomial e c he =>
    have hm := mixedOperator_monomial_one_isWeightedHomogeneous isV w e hp
    rw [he] at hm
    have heq : monomial e c = C c * monomial e (1 : K) := by rw [C_mul_monomial, mul_one]
    rw [heq, mixedOperator_mul_apply, mixedOperator_C]
    change (c • mixedOperator isV (monomial e 1) p).IsWeightedHomogeneous w (a + d)
    simpa only [C_mul'] using hm.C_mul c

end Problem335

end

end OAI
