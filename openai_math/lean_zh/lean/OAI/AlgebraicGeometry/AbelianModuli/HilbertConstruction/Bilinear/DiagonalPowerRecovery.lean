import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LineBundle.ClassGroup
import Mathlib.Algebra.Group.Hom.Basic
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 从对角幂恢复混合配对的幂 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Bilinear.DiagonalPowerRecovery

/-! 对称双线性配对的对角值的幂决定其混合配对值的
相应二倍次幂。 -/
variable {H G : Type*} [CommGroup H] [CommGroup G]

theorem symmetric_bilinear_diagonal_product (B : H →* (H →* G))
    (hs : ∀ x y, B x y = B y x) (x y : H) :
    B (x * y) (x * y) = B x x * B y y * B x y ^ 2 := by
  rw [B.map_mul]
  change B x (x * y) * B y (x * y) = _
  rw [(B x).map_mul, (B y).map_mul, hs y x, pow_two]
  ac_rfl

theorem symmetric_bilinear_pair_power_of_diagonal_power
    (B C : H →* (H →* G)) (hB : ∀ x y, B x y = B y x) (hC : ∀ x y, C x y = C y x)
    (d : ℕ) (hd : ∀ x, B x x ^ d = C x x ^ d) (x y : H) :
    B x y ^ (2 * d) = C x y ^ (2 * d) := by
  have h := hd (x * y)
  rw [symmetric_bilinear_diagonal_product B hB,
    symmetric_bilinear_diagonal_product C hC, mul_pow, mul_pow, mul_pow, mul_pow,
    hd x, hd y] at h
  have hp := mul_left_cancel h
  simpa only [← pow_mul] using hp

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Bilinear.DiagonalPowerRecovery
