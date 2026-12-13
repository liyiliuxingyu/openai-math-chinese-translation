module
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
public import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# 逐系数导子

系数环的导子可延拓为幂级数环的一个导子，
它将变量送至零，且与形式微分可交换。
-/

@[expose] public noncomputable section

namespace OAI.Algebra.PowerSeries

open _root_.PowerSeries

variable {R K : Type*} [CommSemiring R] [CommSemiring K] [Algebra R K]
variable (D : Derivation R K K)

/-- 对形式幂级数的每个系数施以导子。 -/
def coeffDeriv : Derivation R K⟦X⟧ K⟦X⟧ where
  toFun f := mk fun n => D (coeff n f)
  map_add' f g := by ext; simp
  map_smul' r f := by ext; simp
  map_one_eq_zero' := by ext; simp [coeff_one, apply_ite D]
  leibniz' f g := by
    change mk (fun n => D (coeff n (f * g))) =
      f * mk (fun n => D (coeff n g)) + g * mk (fun n => D (coeff n f))
    rw [mul_comm g]
    ext n
    simp only [map_add, coeff_mul, coeff_mk, map_sum, D.leibniz, smul_eq_mul,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intros
    rw [mul_comm _ (D (coeff _ f))]

lemma coeff_coeffDeriv (f : K⟦X⟧) (n : ℕ) : coeff n (coeffDeriv D f) = D (coeff n f) :=
  coeff_mk n (fun i => D (coeff i f))

lemma constantCoeff_coeffDeriv (f : K⟦X⟧) :
    constantCoeff (coeffDeriv D f) = D (constantCoeff f) := by
  simpa using coeff_coeffDeriv D f 0

lemma coeffDeriv_C (x : K) : coeffDeriv D (C x) = C (D x) := by
  ext
  simp [coeff_coeffDeriv, coeff_C, apply_ite D]

lemma coeffDeriv_X : coeffDeriv D X = 0 := by
  ext
  simp [coeff_coeffDeriv, coeff_X, apply_ite D]

/-- 逐系数导子与对变量求导可交换。 -/
lemma derivative_coeffDeriv (f : K⟦X⟧) :
    derivative (coeffDeriv D f) = coeffDeriv D (derivative f) := by
  ext
  simp [coeff_coeffDeriv, coeff_derivative, D.leibniz, mul_comm]

end OAI.Algebra.PowerSeries
