import OAI.AlgebraicGeometry.HilbertScheme.Presentations.Module.RingLocalization
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 环局部化的标量 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Module.RingLocalizationScalars

noncomputable section

/-! 模局部化与环局部化之间的等价保持全部多项式标量作用。 -/

open OAI.AlgebraicGeometry.HilbertScheme.Presentations.Module.RingLocalization.GradedModules

universe u v w

variable {R : Type u} [CommRing R] {A : Type v} [CommRing A] [Algebra R A]
variable (B : Type w) [CommRing B] [Algebra A B] [Algebra R B] [IsScalarTower R A B]

theorem moduleRingLocalizationEquiv_scalar (g a : A) (x : HilbertScheme.Presentations.Module.Fractions.GradedModules.AwayModule g B) :
    HilbertScheme.Presentations.Module.RingLocalization.GradedModules.moduleRingLocalizationEquiv (R := R) B g (a • x) =
      algebraMap A (Localization.Away (algebraMap A B g)) a * HilbertScheme.Presentations.Module.RingLocalization.GradedModules.moduleRingLocalizationEquiv (R := R) B g x := by
  have he := (IsLocalizedModule.iso (Submonoid.powers g)
    (IsScalarTower.toAlgHom A B (Localization.Away (algebraMap A B g))).toLinearMap).map_smul a x
  exact he.trans (Algebra.smul_def a _)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Module.RingLocalizationScalars
