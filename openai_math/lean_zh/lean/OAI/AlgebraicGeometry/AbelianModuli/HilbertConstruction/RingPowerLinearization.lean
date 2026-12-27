import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 环中幂的线性化 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.RingPowerLinearization

noncomputable section

/-! 任意环中一加上某个元素所得之和的幂的一阶部分，环可不交换。 -/

universe u

variable {R : Type u} [Ring R]

theorem ringPower_linearization (x : R) (n : ℕ) :
    ∃ z : R, (1 + x) ^ n = 1 + n • x + x ^ 2 * z := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨z + n • (1 : R) + z * x, ?_⟩
    rw [pow_succ, hz, succ_nsmul]
    simp only [mul_add, add_mul, one_mul, mul_one, pow_two, smul_mul_assoc, mul_smul_comm, mul_assoc]
    abel

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.RingPowerLinearization
