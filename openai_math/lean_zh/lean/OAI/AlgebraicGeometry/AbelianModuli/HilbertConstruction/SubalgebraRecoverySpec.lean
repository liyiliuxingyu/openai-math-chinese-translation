import Mathlib.AlgebraicGeometry.Pullbacks
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 子代数的谱的恢复 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.SubalgebraRecoverySpec

noncomputable section

/-! 系数子代数的典范恢复态射，其环结构在定义时即已固定。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u v

abbrev subalgebraBaseScheme
    {C : Type v} {R : Type u} [CommRing C] [CommRing R] [Algebra C R] (D : Subalgebra C R) : Scheme.{u} :=
  Spec (.of D)

def subalgebraRecoverySpec
    {C : Type v} {R : Type u} [CommRing C] [CommRing R] [Algebra C R] (D : Subalgebra C R) :
    Spec (.of R) ⟶ subalgebraBaseScheme D := Spec.map (CommRingCat.ofHom D.val.toRingHom)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.SubalgebraRecoverySpec
