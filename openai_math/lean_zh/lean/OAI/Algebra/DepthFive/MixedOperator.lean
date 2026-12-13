import Mathlib
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

/-! 秩度量所用的完整微分与乘法代换。
由 `isV` 选中的变量按偏微分作用，其余变量
按乘法作用。由于这两组变量互不相交，各算子
彼此可交换，因而多项式代换是代数同态。 -/

noncomputable section

namespace Problem335

open MvPolynomial

universe u v
variable {K : Type u} [CommSemiring K] {σ : Type v}

/-- 在任意交换半环上，形式偏导数可交换。 -/
theorem pderiv_pderiv_comm (i j : σ) (p : MvPolynomial σ K) :
    pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  classical
  by_cases h : i = j
  · subst j; rfl
  ext m
  simp only [coeff_pderiv, Finsupp.add_apply, Finsupp.single_apply,
    ite_eq_right h, ite_eq_right (Ne.symm h), add_zero]
  rw [add_right_comm m (Finsupp.single i 1) (Finsupp.single j 1)]
  ring

/-- 指派给单个变量的自同态。 -/
def variableOperator (isV : σ → Bool) (i : σ) :
    Module.End K (MvPolynomial σ K) :=
  if isV i then (pderiv i).toLinearMap else LinearMap.mulLeft K (X i)

@[simp] theorem variableOperator_of_true (isV : σ → Bool) (i : σ)
    (h : isV i = true) (p : MvPolynomial σ K) :
    variableOperator isV i p = pderiv i p := by
  simp [variableOperator, h]

@[simp] theorem variableOperator_of_false (isV : σ → Bool) (i : σ)
    (h : isV i = false) (p : MvPolynomial σ K) :
    variableOperator isV i p = X i * p := by
  simp [variableOperator, h]

/-- 指派给任意两个变量的算子可交换。 -/
theorem variableOperator_comm (isV : σ → Bool) (i j : σ) :
    Commute (variableOperator (K := K) isV i) (variableOperator isV j) := by
  classical
  change variableOperator isV i * variableOperator isV j =
    variableOperator isV j * variableOperator isV i
  apply LinearMap.ext
  intro p
  change variableOperator isV i (variableOperator isV j p) =
    variableOperator isV j (variableOperator isV i p)
  cases hi : isV i <;> cases hj : isV j
  · simp [variableOperator, hi, hj, mul_left_comm]
  · have hij : i ≠ j := by intro h; subst j; simp_all
    simp [variableOperator, hi, hj, pderiv_X_of_ne hij]
  · have hji : j ≠ i := by intro h; subst j; simp_all
    simp [variableOperator, hi, hj, pderiv_X_of_ne hji]
  · simpa [variableOperator, hi, hj] using pderiv_pderiv_comm i j p

open scoped IsMulCommutative in
/-- 对 `V` 中的变量代入微分算子，对补集中的变量代入乘法算子。
这是完整的算子，尚未取双次数分量，也未限制
到有限维齐次源空间和目标空间。 -/
def mixedOperator (isV : σ → Bool) :
    MvPolynomial σ K →ₐ[K] Module.End K (MvPolynomial σ K) := by
  let A := Algebra.adjoin K (Set.range (variableOperator (K := K) isV))
  let : IsMulCommutative A := Algebra.isMulCommutative_adjoin K (by
    rintro x ⟨i, rfl⟩ y ⟨j, rfl⟩ _
    exact variableOperator_comm (K := K) isV i j)
  exact A.val.comp (MvPolynomial.aeval fun i =>
    (⟨variableOperator isV i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : A))

@[simp] theorem mixedOperator_X (isV : σ → Bool) (i : σ) :
    mixedOperator (K := K) isV (X i) = variableOperator isV i := by
  simp [mixedOperator]

@[simp] theorem mixedOperator_C (isV : σ → Bool) (a : K) :
    mixedOperator isV (C a) = a • (1 : Module.End K (MvPolynomial σ K)) := by
  simp [mixedOperator, Algebra.algebraMap_eq_smul_one]

@[simp] theorem mixedOperator_add (isV : σ → Bool) (p q : MvPolynomial σ K) :
    mixedOperator isV (p + q) = mixedOperator isV p + mixedOperator isV q :=
  map_add _ _ _

/-- 完整算子保持乘积（投影后用于计算有限秩的映射则不保持乘积）。 -/
@[simp] theorem mixedOperator_mul (isV : σ → Bool) (p q : MvPolynomial σ K) :
    mixedOperator isV (p * q) = mixedOperator isV p * mixedOperator isV q :=
  map_mul _ _ _

theorem mixedOperator_mul_apply (isV : σ → Bool) (p q f : MvPolynomial σ K) :
    mixedOperator isV (p * q) f = mixedOperator isV p (mixedOperator isV q f) := by
  rw [mixedOperator_mul]
  rfl

end Problem335

end

end OAI
