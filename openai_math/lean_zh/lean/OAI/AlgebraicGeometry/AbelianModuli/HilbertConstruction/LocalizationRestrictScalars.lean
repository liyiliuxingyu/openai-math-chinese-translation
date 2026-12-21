import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Coefficient.ModulePresheaf
import Mathlib.Algebra.Module.LocalizedModule.Basic
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 局部化与标量限制 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LocalizationRestrictScalars

noncomputable section

/-! 截面的局部化与系数环的限制相容。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

theorem moduleCat_localization_restrictScalars
    {R A : Type u} [CommRing R] [CommRing A] (φ : R →+* A) (r : R)
    {M N : ModuleCat.{u} A} (a : M ⟶ N) [IsLocalizedModule.Away (φ r) a.hom] :
    IsLocalizedModule.Away r ((ModuleCat.restrictScalars φ).map a).hom := by
  let : Algebra R A := φ.toAlgebra
  let : Module R M := Module.compHom M φ
  let : Module R N := Module.compHom N φ
  let : IsScalarTower R A M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let : IsScalarTower R A N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact IsLocalizedModule.restrictScalars_powers r a.hom

theorem coefficientSection_localization_restrictScalars
    {X : Scheme.{u}} {R A : Type u} [CommRing R] [CommRing A]
    (φ : R →+* A) (c : A →+* Γ(X, ⊤)) (M : X.Modules) (U : X.Opens) (r : R)
    [IsLocalizedModule.Away (φ r) ((Coefficient.ModulePresheaf.coefficientModulePresheaf c M).map U.leTop.op).hom] :
    IsLocalizedModule.Away r ((Coefficient.ModulePresheaf.coefficientModulePresheaf (c.comp φ) M).map U.leTop.op).hom :=
  moduleCat_localization_restrictScalars φ r ((Coefficient.ModulePresheaf.coefficientModulePresheaf c M).map U.leTop.op)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LocalizationRestrictScalars
