import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Coefficient.PushforwardStructureComparison
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Coefficient.PullbackSectionMap
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Tensor.PullbackUnits
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 模的张量比较映射的目标 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Structure.ModuleTensorTarget

noncomputable section

/-! 结构模张量比较映射的目标可与逆像开集上的普通函数等同，其单位截面映射就是正则函数的实际拉回。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}} {R : Type u} [CommRing R] (a : Y ⟶ X) (f : R →+* Γ(X, ⊤))

def baseChangedStructureModuleSectionsIso :
    Coefficient.ModulePresheaf.coefficientModulePresheaf f
      ((Scheme.Modules.pushforward a).obj ((Scheme.Modules.pullback a).obj (Line.Bundles.structureModule X))) ≅
        Tensor.SectionModules.inverseImageSectionModules a f :=
  (Coefficient.ModulePresheafFunctor.coefficientModulePresheafFunctor f).mapIso ((Scheme.Modules.pushforward a).mapIso (Line.Bundles.structureModulePullbackIso a)) ≪≫
    Coefficient.PushforwardStructureComparison.coefficientPushforwardStructureIso a f

theorem baseChangedStructureModuleSectionsIso_apply (U : X.Opens)
    (x : (Coefficient.ModulePresheaf.coefficientModulePresheaf f
      ((Scheme.Modules.pushforward a).obj ((Scheme.Modules.pullback a).obj (Line.Bundles.structureModule X)))).obj (.op U)) :
    (baseChangedStructureModuleSectionsIso a f).hom.app (.op U) x =
      (Line.Bundles.structureModulePullbackIso a).hom.app (a ⁻¹ᵁ U) x := rfl

theorem baseChangedStructureModuleSectionsIso_unit (U : X.Opens)
    (r : (Coefficient.ModulePresheaf.coefficientModulePresheaf f (Line.Bundles.structureModule X)).obj (.op U)) :
    (baseChangedStructureModuleSectionsIso a f).hom.app (.op U)
      ((Coefficient.PullbackSectionMap.coefficientPullbackSectionPresheafMap a f (Line.Bundles.structureModule X)).app (.op U) r) = a.app U r :=
  congrArg (fun z : Line.Bundles.structureModule X ⟶ (Scheme.Modules.pushforward a).obj (Line.Bundles.structureModule Y) => z.app U r)
    (Tensor.PullbackUnits.structureModulePullbackIso_unit a)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Structure.ModuleTensorTarget
