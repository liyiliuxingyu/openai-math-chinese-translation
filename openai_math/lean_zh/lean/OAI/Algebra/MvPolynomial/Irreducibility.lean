module
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
public import OAI.Algebra.MvPolynomial.DegreeSubstitution
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# 由光滑点处的接触阶数判定不可约性

设 `p` 的总次数为 `d`。假设一条次数至多为 `n` 的多项式曲线
在一个光滑点处与超曲面 `p = 0` 的接触阶数大于 `(d - 1) * n`。
则 `p` 不可约。事实上，任意非常数因子都必在该点为零，
因为剩下的因子的次数至多为 `d - 1`。若有两个因子在该点为零，
则它们的乘积的所有偏导数也都在该点为零。

例如，若某条直线在一个光滑点处与三次曲线有三阶接触，则这条三次曲线不可约。
下面的阶数假设还要求曲线不完全落在该超曲面上，
因为零多项式的 `natTrailingDegree` 为零。
-/

namespace OAI.Algebra.MvPolynomial

public section

open _root_.MvPolynomial

variable {ι K L : Type*} [Field K] [Field L] [Algebra K L] {p : MvPolynomial ι K}
  {g : ι → Polynomial L} {n : ℕ}

/-- 每个非单位因子在接触点处都为零。 -/
theorem aeval_eq_zero_of_dvd_of_lt_natTrailingDegree (hg : ∀ i, (g i).natDegree ≤ n)
    (ht : (p.totalDegree - 1) * n < (aeval g p).natTrailingDegree)
    {a : MvPolynomial ι K} (ha : a ∣ p) (hu : ¬ IsUnit a) :
    aeval (fun i => (g i).eval 0) a = 0 := by
  obtain ⟨b, rfl⟩ := ha
  rw [map_mul] at ht
  have ne : aeval g a * aeval g b ≠ 0 := by
    intro e
    simp [e] at ht
  obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp ne
  have a0 : a ≠ 0 := fun e => ha (by rw [e, map_zero])
  have b0 : b ≠ 0 := fun e => hb (by rw [e, map_zero])
  have pos : 0 < a.totalDegree := by
    by_contra! h
    have e := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)
    have : a.coeff 0 ≠ 0 := fun c => a0 (e.trans (by rw [c, map_zero]))
    exact hu (e.symm ▸ (isUnit_iff_ne_zero.mpr this).map C)
  have d : b.totalDegree ≤ (a * b).totalDegree - 1 := by
    rw [totalDegree_mul_of_isDomain a0 b0]
    omega
  have bound := (Polynomial.natTrailingDegree_le_natDegree (aeval g b)).trans
    ((natDegree_aeval_le hg b).trans (Nat.mul_le_mul_right n d))
  rw [Polynomial.natTrailingDegree_mul ha hb] at ht
  have hpos : 0 < (aeval g a).natTrailingDegree := by omega
  let φ := (Polynomial.aeval (R := L) (0 : L)).restrictScalars K
  change aeval (fun i => φ (g i)) a = 0
  rw [← comp_aeval_apply]
  exact (Polynomial.coeff_zero_eq_eval_zero _).symm.trans
    (Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hpos)

/-- 若在某个偏导数非零的点处有高阶接触，
则必不可约。 -/
theorem irreducible_of_lt_natTrailingDegree (hg : ∀ i, (g i).natDegree ≤ n)
    (ht : (p.totalDegree - 1) * n < (aeval g p).natTrailingDegree)
    {i : ι} (hi : aeval (fun j => (g j).eval 0) (pderiv i p) ≠ 0) :
    Irreducible p := by
  constructor
  · intro hu
    have d := Polynomial.natDegree_eq_zero_of_isUnit (hu.map (aeval g))
    have := Polynomial.natTrailingDegree_le_natDegree (aeval g p)
    omega
  · intro a b e
    by_contra! h
    have za := aeval_eq_zero_of_dvd_of_lt_natTrailingDegree hg ht ⟨b, e⟩ h.1
    have zb := aeval_eq_zero_of_dvd_of_lt_natTrailingDegree hg ht ⟨a, e.trans (mul_comm ..)⟩ h.2
    exact hi (by rw [e, pderiv_mul, map_add, map_mul, map_mul, za, zb]; simp)

end

end OAI.Algebra.MvPolynomial
