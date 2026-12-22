import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Multiplication.GeometricFibers
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Proper.GeometricFiberFiniteness
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 乘法态射的有限性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 在任意基底上，极化阿贝尔概形的正整数乘法态射及其挠子群概形均有限。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped _root_.CategoryTheory.MonObj _root_.CategoryTheory.Obj

universe u

variable {S : Scheme.{u}} {g N : ℕ} {δ : Fin g → ℕ}
variable (A : PolarizationData.PolarizedAbelianWithFullLevel g δ N S)

theorem PolarizationData.PolarizedAbelianWithFullLevel.multiplication_isFinite (n : ℕ) (hn : 0 < n) :
    IsFinite (A.abelian.multiplication n).left :=
  Proper.GeometricFiberFiniteness.proper_isFinite_of_geometric_fieldPullbacks (A.abelian.multiplication n).left
    (A.multiplication_geometricFiber_isFinite n hn)

theorem PolarizationData.PolarizedAbelianWithFullLevel.torsionScheme_isFinite_overBase (n : ℕ) (hn : 0 < n) :
    IsFinite (A.abelian.torsionScheme n).hom := by
  have : IsFinite (A.abelian.multiplication n).left := A.multiplication_isFinite n hn
  exact inferInstanceAs (IsFinite (Limits.pullback.snd (A.abelian.multiplication n).left η[A.abelian.scheme].left))

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
