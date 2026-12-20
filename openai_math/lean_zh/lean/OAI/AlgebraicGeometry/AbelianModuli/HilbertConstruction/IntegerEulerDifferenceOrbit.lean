import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LineBundle.EulerShifts
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LineBundle.ClassGroup
import Mathlib.Algebra.Group.ForwardDiff
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 整数 Euler 轨道的差分 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.IntegerEulerDifferenceOrbit

noncomputable section

/-! 沿线丛类的幂所作的张量差分，恰为
其整数 Euler 轨道的通常向前差分。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
universe u

theorem lineBundleEulerDifference_power_orbit {X : Scheme.{u}}
    (a : Line.Bundles.LineBundle.IsoClass X) (f : Line.Bundles.LineBundle.IsoClass X → ℤ) (d : ℤ) (n : ℕ) (z : ℤ) :
    ((LineBundle.EulerShifts.lineBundleEulerShift X (a ^ d) - 1) ^ n) f (a ^ z) =
      (fwdDiff d)^[n] (fun w : ℤ => f (a ^ w)) z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Function.iterate_succ_apply']
    change ((LineBundle.EulerShifts.lineBundleEulerShift X (a ^ d) - 1) ^ n) f (a ^ z * a ^ d) -
        ((LineBundle.EulerShifts.lineBundleEulerShift X (a ^ d) - 1) ^ n) f (a ^ z) =
      (fwdDiff d)^[n] (fun w : ℤ => f (a ^ w)) (z + d) -
        (fwdDiff d)^[n] (fun w : ℤ => f (a ^ w)) z
    rw [← zpow_add, ih, ih]

theorem lineBundleEulerDifference_mixed_orbit {X : Scheme.{u}}
    (a : Line.Bundles.LineBundle.IsoClass X) (f : Line.Bundles.LineBundle.IsoClass X → ℤ) (d : ℤ) (n : ℕ) :
    ((LineBundle.EulerShifts.lineBundleEulerShift X a - 1) * (LineBundle.EulerShifts.lineBundleEulerShift X (a ^ d) - 1) ^ n) f 1 =
      fwdDiff 1 ((fwdDiff d)^[n] (fun w : ℤ => f (a ^ w))) 0 := by
  have h₁ := lineBundleEulerDifference_power_orbit a f d n 1
  have h₀ := lineBundleEulerDifference_power_orbit a f d n 0
  change ((LineBundle.EulerShifts.lineBundleEulerShift X (a ^ d) - 1) ^ n) f (1 * a) -
      ((LineBundle.EulerShifts.lineBundleEulerShift X (a ^ d) - 1) ^ n) f 1 = _
  simp only [zpow_one] at h₁
  rw [one_mul, h₁]
  rw [zpow_zero] at h₀
  rw [h₀]
  rfl

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.IntegerEulerDifferenceOrbit
