import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Coefficient.ModulePresheafFunctor
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.AlgebraSectionModules
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 结构模的比较 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Coefficient.StructureModuleComparison

noncomputable section

/-! 结构模的带系数截面与系数代数预层的底层模一致。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {X : Scheme.{u}} {R : Type u} [CommRing R] (f : R →+* Γ(X, ⊤))

def coefficientStructureModuleComponent (U : X.Opens) :
    (ModulePresheaf.coefficientModulePresheaf f (Line.Bundles.structureModule X)).obj (.op U) ≃ₗ[R]
      (AlgebraSectionModules.algebraSectionModulePresheaf f).obj (.op U) where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def coefficientStructureModuleIso :
    ModulePresheaf.coefficientModulePresheaf f (Line.Bundles.structureModule X) ≅ AlgebraSectionModules.algebraSectionModulePresheaf f :=
  NatIso.ofComponents (fun U => (coefficientStructureModuleComponent f U.unop).toModuleIso) (by
    intro U V h
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Coefficient.StructureModuleComparison
