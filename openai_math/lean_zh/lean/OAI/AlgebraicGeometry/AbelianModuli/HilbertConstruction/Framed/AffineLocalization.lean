import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Scalar.Nonvanishing
import Mathlib.AlgebraicGeometry.AffineScheme
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 仿射局部化 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Framed.AffineLocalization

noncomputable section

/-!
在仿射概形的整体标架下，截面非零开集上的正则函数
可以用该截面坐标的幂作分母。
-/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {X : Scheme.{u}} [IsAffine X] {L : X.Modules}

/-- 在线丛的整体标架下，截面非零开集的函数环
就是在其坐标处的局部化。 -/
theorem framed_nonvanishing_localization (e s : Line.Bundles.structureModule X ⟶ L) [IsIso e] :
    letI := (Ample.LineBundles.sectionNonvanishing s).ι.appTop.hom.toAlgebra
    IsLocalization.Away (Frame.Coordinates.frameCoordinate e s) Γ((Ample.LineBundles.sectionNonvanishing s).toScheme, ⊤) := by
  rw [Scalar.Nonvanishing.sectionNonvanishing_frameCoordinate e s]
  exact Γ_restrict_isLocalization X (Frame.Coordinates.frameCoordinate e s)

/-- 将截面非零开集上的函数乘以分母坐标的一个正次幂后，
可得到一个整体分子。 -/
theorem framed_nonvanishing_clear_denominator (e s : Line.Bundles.structureModule X ⟶ L) [IsIso e]
    (r : Γ((Ample.LineBundles.sectionNonvanishing s).toScheme, ⊤)) :
    ∃ (n : ℕ) (_ : 0 < n) (b : Γ(X, ⊤)),
      (Ample.LineBundles.sectionNonvanishing s).ι.appTop b =
        ((Ample.LineBundles.sectionNonvanishing s).ι.appTop (Frame.Coordinates.frameCoordinate e s)) ^ n * r := by
  let c := Frame.Coordinates.frameCoordinate e s
  let a := (Ample.LineBundles.sectionNonvanishing s).ι.appTop.hom
  let := a.toAlgebra
  have : IsLocalization.Away c Γ((Ample.LineBundles.sectionNonvanishing s).toScheme, ⊤) :=
    framed_nonvanishing_localization e s
  obtain ⟨⟨b, ⟨_, n, rfl⟩⟩, hb⟩ := IsLocalization.surj (Submonoid.powers c) r
  have hb' : a b = a c ^ n * r := by
    change r * a (c ^ n) = a b at hb
    exact hb.symm.trans (by rw [map_pow, mul_comm])
  refine ⟨n + 1, Nat.zero_lt_succ n, c * b, ?_⟩
  change a (c * b) = a c ^ (n + 1) * r
  rw [map_mul, hb', pow_succ']
  exact (mul_assoc _ _ _).symm

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Framed.AffineLocalization
