import OAI.Algebra.DepthFive.MixedOperator
import OAI.Algebra.DepthFive.IntegerRank
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

noncomputable section

namespace Problem335

open MvPolynomial

variable {K L σ : Type*} [CommSemiring K] [CommSemiring L]

/-- 系数扩张与每一步微分或乘法运算可交换。 -/
theorem map_variableOperator (f : K →+* L) (isV : σ → Bool) (i : σ)
    (p : MvPolynomial σ K) :
    map f (variableOperator isV i p) = variableOperator isV i (map f p) := by
  cases hi : isV i <;> simp [variableOperator, hi, pderiv_map]

/-- 完整的混合算子关于任意系数半环同态均具有自然性。
特别地，其未归一化的整数矩阵可扩张到任意域。 -/
theorem map_mixedOperator (f : K →+* L) (isV : σ → Bool)
    (p q : MvPolynomial σ K) :
    map f (mixedOperator isV p q) = mixedOperator isV (map f p) (map f q) := by
  induction p using MvPolynomial.induction_on generalizing q with
  | C a =>
      simp [smul_eq_C_mul]
  | add p r hp hr =>
      simp [hp, hr]
  | mul_X p i hp =>
      rw [mixedOperator_mul_apply, map_mul, mixedOperator_mul_apply,
        hp, map_X, mixedOperator_X, mixedOperator_X, map_variableOperator]

/-- 任取源单项式和目标单项式后得到的系数矩阵。
当所选单项式遍历双次数纤维时，这就是限制后的算子
在未归一化单项式基下的矩阵。 -/
def mixedMonomialMatrix {I J : Type*} (isV : σ → Bool)
    (p : MvPolynomial σ K) (source : I → σ →₀ ℕ) (target : J → σ →₀ ℕ) :
    Matrix J I K :=
  fun j i => (mixedOperator isV p (monomial (source i) 1)).coeff (target j)

theorem mixedMonomialMatrix_map {I J : Type*} (f : K →+* L)
    (isV : σ → Bool) (p : MvPolynomial σ K)
    (source : I → σ →₀ ℕ) (target : J → σ →₀ ℕ) :
    mixedMonomialMatrix isV (map f p) source target =
      (mixedMonomialMatrix isV p source target).map f := by
  ext j i
  have h := congrArg (fun polynomial => polynomial.coeff (target j))
    (map_mixedOperator f isV p (monomial (source i) 1))
  simpa [mixedMonomialMatrix, coeff_map] using h.symm

/-- 在特征为零的情形下，整系数混合算子的单项式矩阵的秩与具体的域无关，
无需在两个域之间存在嵌入。 -/
theorem integer_mixedMonomialMatrix_rank_eq
    {I J : Type*} [Fintype I] [Fintype J]
    (K L : Type*) [Field K] [CharZero K] [Field L] [CharZero L]
    (isV : σ → Bool) (p : MvPolynomial σ ℤ)
    (source : I → σ →₀ ℕ) (target : J → σ →₀ ℕ) :
    (mixedMonomialMatrix isV (map (Int.castRingHom K) p) source target).rank =
      (mixedMonomialMatrix isV (map (Int.castRingHom L) p) source target).rank := by
  rw [mixedMonomialMatrix_map, mixedMonomialMatrix_map]
  exact integer_matrix_rank_eq K L _

end Problem335

end

end OAI
