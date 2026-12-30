import OAI.AlgebraicGeometry.SheafCohomology.Cech.SchemeModuleBaseBasic
import OAI.AlgebraicGeometry.SheafCohomology.Projective.Invertible
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 基底结构层的截面 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.BaseStructureSections

noncomputable section

/-! 在基底上线性的结构层模中，对实际的常值函数一
作标量乘法，所得的就是原来的函数拉回。 -/

universe u
open _root_.CategoryTheory _root_.AlgebraicGeometry Opposite
open _root_.AlgebraicGeometry.Scheme.Modules

variable {X S : Scheme.{u}} (f : X ⟶ S)

def baseStructureUnitMap : Γ(S, ⊤) →ₗ[Γ(S, ⊤)] (SheafCohomology.Cech.SchemeModuleBaseBasic.Scheme.Modules.baseModulePresheaf f (SheafCohomology.Projective.Invertible.Scheme.Modules.unitObj X)).obj (op ⊤) :=
  LinearMap.toSpanSingleton Γ(S, ⊤) _ (1 : Γ(X, ⊤))

theorem baseStructureUnitMap_apply (r : Γ(S, ⊤)) :
    baseStructureUnitMap f r = f.appTop r := by
  change (X.presheaf.map (𝟙 (op (⊤ : X.Opens)))).hom (f.appTop r) * 1 = f.appTop r
  rw [CategoryTheory.Functor.map_id]
  exact mul_one _

theorem baseStructureUnitMap_bijective [IsIso f.appTop] :
    Function.Bijective (baseStructureUnitMap f) := by
  have he : (baseStructureUnitMap f : Γ(S, ⊤) → Γ(X, ⊤)) = (f.appTop : Γ(S, ⊤) → Γ(X, ⊤)) :=
    funext (baseStructureUnitMap_apply f)
  rw [he]
  exact ConcreteCategory.bijective_of_isIso f.appTop

end

end OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.BaseStructureSections
