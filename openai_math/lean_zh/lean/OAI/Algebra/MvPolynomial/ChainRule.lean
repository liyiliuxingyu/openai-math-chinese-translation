module
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# 将导子作用于多项式

偏导数给出取值于任意模中的导子的链式法则。
这包括导子取值于一个理想的情形。
-/

public section

namespace OAI.Algebra.MvPolynomial

open _root_.MvPolynomial

variable {ι R S M : Type*} [Fintype ι] [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- 把导子作用于多项式在代数元素上的取值。 -/
theorem derivation_aeval [CommSemiring S] [Algebra R S] [Module S M] [IsScalarTower R S M]
    (D : Derivation R S M) (x : ι → S) (p : MvPolynomial ι R) :
    D (aeval x p) = ∑ i, aeval x (pderiv i p) • D (x i) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_smul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [Derivation.leibniz, map_add, smul_eq_mul, map_mul, aeval_X, pderiv_X, hp,
      add_smul, Finset.sum_add_distrib]
    simp [Pi.single_apply, Finset.smul_sum, mul_smul]

/-- 由导子在各个变量上的值计算它在多项式上的值。 -/
theorem derivation_apply [Module (MvPolynomial ι R) M] [IsScalarTower R (MvPolynomial ι R) M]
    (D : Derivation R (MvPolynomial ι R) M) (p : MvPolynomial ι R) :
    D p = ∑ i, pderiv i p • D (X i) := by
  simpa only [aeval_X_left_apply] using derivation_aeval D X p

/-- `p` 在 `x` 处沿方向 `v` 的方向导数。 -/
noncomputable def evalDirectionalDeriv (p : MvPolynomial ι R) (x v : ι → R) : R :=
  ∑ i, eval x (pderiv i p) * v i

theorem evalDirectionalDeriv_eq_sum (p : MvPolynomial ι R) (x v : ι → R) :
    evalDirectionalDeriv p x v = ∑ i, eval x (pderiv i p) * v i := by rfl

theorem evalDirectionalDeriv_map [CommSemiring S] (p : MvPolynomial ι R) (f : R →+* S)
    (x v : ι → R) :
    evalDirectionalDeriv (map f p) (f ∘ x) (f ∘ v) = f (evalDirectionalDeriv p x v) := by
  simp only [evalDirectionalDeriv, pderiv_map, eval_map, Function.comp_apply, map_sum, map_mul,
    eval₂_comp]

end OAI.Algebra.MvPolynomial
