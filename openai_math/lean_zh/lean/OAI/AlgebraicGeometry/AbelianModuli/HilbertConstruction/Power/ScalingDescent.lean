import Mathlib.Data.Nat.Basic
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 由倍数作下降 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Power.ScalingDescent

/-! 若将指数乘以一个大于一的固定整数后得到的消失性可以下降到原指数，则可由最终消失推出对所有正指数都消失。 -/

theorem powerScalingDescent (P : ℕ → Prop) {d : ℕ} (hd : 1 < d)
    (step : ∀ m, P (m * d) → P m) (eventual : ∃ B, ∀ m, B ≤ m → P m)
    (m : ℕ) (hm : 0 < m) : P m := by
  obtain ⟨B, hB⟩ := eventual
  have hiter : ∀ k, P (m * d ^ k) → P m := by
    intro k
    induction k with
    | zero => simpa only [Nat.pow_zero, Nat.mul_one] using (id : P m → P m)
    | succ k ih =>
        intro h
        apply ih
        apply step
        simpa only [Nat.pow_succ, Nat.mul_assoc] using h
  apply hiter B
  apply hB
  exact Nat.le_trans (Nat.le_of_lt (Nat.lt_pow_self hd)) (Nat.le_mul_of_pos_left (d ^ B) hm)

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Power.ScalingDescent
