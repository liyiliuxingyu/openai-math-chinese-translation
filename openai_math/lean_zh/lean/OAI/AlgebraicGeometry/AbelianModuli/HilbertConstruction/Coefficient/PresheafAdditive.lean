import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Coefficient.ModulePresheafFunctor
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.FunctorCategory
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 预层的可加性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Coefficient.PresheafAdditive

noncomputable section

/-! 系数模预层对层态射的依赖是可加的。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

instance coefficientPresheaf_preadditive {X : Scheme.{u}} {R : Type u} [CommRing R] :
    Preadditive (TopCat.Presheaf (ModuleCat.{u} R) X) :=
  inferInstanceAs (Preadditive (X.Opensᵒᵖ ⥤ ModuleCat.{u} R))

instance coefficientModulePresheafFunctor_additive {X : Scheme.{u}} {R : Type u} [CommRing R]
    (c : R →+* Γ(X, ⊤)) : (ModulePresheafFunctor.coefficientModulePresheafFunctor c).Additive where
  map_add := by
    intro M N f g
    apply NatTrans.ext
    funext U
    apply ModuleCat.hom_ext
    ext x
    rfl

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Coefficient.PresheafAdditive
