/-
源自 AINTLIB 中的下列文件
  projects/ModularCurves/ModularCurves/ForMathlib/TotalComplexUpNat.lean
上游 AINTLIB 仓库采用 Apache 2.0 许可证。
本文件已作修改。
-/
import Mathlib.Algebra.Homology.TotalComplexSymmetry
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 第一象限全复形的符号 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.FirstQuadrantTotalSigns.TotalComplex

/-!
# 第一象限双复形的全复形

给出以自然数为指标的上链复形所用的标准符号，从而可将 mathlib
已有的全复形构造用于第一象限双复形。
-/

open _root_.ComplexShape

/-- 以自然数为指标的上链复形的标准张量积符号。 -/
instance upNat_tensorSigns : TensorSigns (up ℕ) where
  ε' := MonoidHom.mk' (fun n : Multiplicative ℕ ↦ (-1 : ℤˣ) ^ n.toAdd) (by
    intro m n
    exact pow_add (-1 : ℤˣ) m.toAdd n.toAdd)
  rel_add p q r hpq := by
    change p + r + 1 = q + r
    change p + 1 = q at hpq
    omega
  add_rel p q r hpq := by
    change r + p + 1 = r + q
    change p + 1 = q at hpq
    omega
  ε'_succ := by
    rintro p _ rfl
    change (-1 : ℤˣ) ^ (p + 1) = -((-1 : ℤˣ) ^ p)
    calc
      (-1 : ℤˣ) ^ (p + 1) = (-1 : ℤˣ) ^ p * (-1 : ℤˣ) :=
        pow_succ _ _
      _ = -((-1 : ℤˣ) ^ p) := by rw [mul_neg, mul_one]

@[simp]
lemma ε_up_ℕ (n : ℕ) : (up ℕ).ε n = (-1 : ℤˣ) ^ n :=
  rfl

/-- 第一象限全复形的标准 Koszul 对称性。 -/
instance upNat_totalComplexShapeSymmetry :
    TotalComplexShapeSymmetry (up ℕ) (up ℕ) (up ℕ) where
  symm p q := add_comm q p
  σ p q := (-1 : ℤˣ) ^ (p * q)
  σ_ε₁ := by
    rintro p _ rfl q
    dsimp
    rw [mul_one, add_mul, one_mul]
    calc
      (-1 : ℤˣ) ^ (p * q) =
          ((-1 : ℤˣ) ^ q * (-1 : ℤˣ) ^ q) * (-1 : ℤˣ) ^ (p * q) := by
        rw [Int.units_mul_self, one_mul]
      _ = (-1 : ℤˣ) ^ q *
          ((-1 : ℤˣ) ^ (p * q) * (-1 : ℤˣ) ^ q) := by
        ac_rfl
      _ = (-1 : ℤˣ) ^ q * (-1 : ℤˣ) ^ (p * q + q) := by
        exact congrArg (fun z ↦ (-1 : ℤˣ) ^ q * z)
          (pow_add (-1 : ℤˣ) (p * q) q).symm
  σ_ε₂ := by
    rintro p q _ rfl
    dsimp
    rw [one_mul, mul_add, mul_one]
    exact (pow_add (-1 : ℤˣ) (p * q) p).symm

@[simp]
lemma σ_up_ℕ (p q : ℕ) :
    σ (up ℕ) (up ℕ) (up ℕ) p q = (-1 : ℤˣ) ^ (p * q) :=
  rfl

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.FirstQuadrantTotalSigns.TotalComplex
