import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Coefficient.PullbackSectionValues
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Coefficient.OpenPullbackValues
import Mathlib.LinearAlgebra.TensorProduct.Map
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 张量积的源 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.OpenPullback.TensorSource

noncomputable section

/-! 限制到开子概形给出截面取值之间实际的系数线性等价，进而也给出它们作标量扩张后的等价。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}} {R : Type u} [CommRing R]
variable (a : Y ⟶ X) [IsOpenImmersion a] (f : R →+* Γ(X, ⊤)) (M : X.Modules)

theorem coefficientPullbackSectionValueMap_bijective_of_open (U : X.Opens) (hU : U ≤ a.opensRange) :
    Function.Bijective (Coefficient.PullbackSectionValues.coefficientPullbackSectionValueMap a f M U) :=
  (ConcreteCategory.isIso_iff_bijective (Coefficient.OpenPullbackValues.coefficientOpenPullbackValueIso a f M U hU).hom).mp inferInstance

def coefficientOpenPullbackSectionEquiv (U : X.Opens) (hU : U ≤ a.opensRange) :
    (Coefficient.ModulePresheaf.coefficientModulePresheaf f M).obj (.op U) ≃ₗ[R]
      (Coefficient.ModulePresheaf.coefficientModulePresheaf (a.appTop.hom.comp f) ((Scheme.Modules.pullback a).obj M)).obj (.op (a ⁻¹ᵁ U)) :=
  LinearEquiv.ofBijective (Coefficient.PullbackSectionValues.coefficientPullbackSectionValueMap a f M U)
    (coefficientPullbackSectionValueMap_bijective_of_open a f M U hU)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.OpenPullback.TensorSource
