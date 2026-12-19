import Mathlib.Data.Int.GCD
import Mathlib.Algebra.Module.NatInt
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 模中除去互素整数因子 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.CoprimeIntegerModuleDivision

noncomputable section

/-! 利用裴蜀等式，可在任意阿贝尔群的整除关系中消去一个互素的整数因子。 -/

universe u

variable {M : Type u} [AddCommGroup M]

theorem coprime_nsmul_division (n m : ℕ) (hcop : n.Coprime m) (x c : M)
    (hc : n • x = m • c) : ∃ y : M, m • y = x := by
  let a := Nat.gcdA n m
  let b := Nat.gcdB n m
  have hab : (n : ℤ) * a + (m : ℤ) * b = 1 := by
    simpa only [hcop.gcd_eq_one, Int.natCast_one] using (Nat.gcd_eq_gcd_ab n m).symm
  refine ⟨a • c + b • x, ?_⟩
  calc
    m • (a • c + b • x) = a • (m • c) + b • (m • x) := by
      rw [nsmul_add, smul_comm m a c, smul_comm m b x]
    _ = a • (n • x) + b • (m • x) := congrArg (fun z => a • z + b • (m • x)) hc.symm
    _ = ((n : ℤ) * a + (m : ℤ) * b) • x := by
      simp only [add_smul, mul_smul, natCast_zsmul]
      rw [smul_comm a n x, smul_comm b m x]
    _ = x := by rw [hab, one_smul]

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.CoprimeIntegerModuleDivision
