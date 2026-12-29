/-
源自 AINTLIB
  projects/ModularCurves/ModularCurves/ForMathlib/SchemeModuleSheaf.lean
上游 AINTLIB 仓库采用 Apache 2.0 许可证。
本文件已作修改。
-/
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.CategoryTheory.Adjunction.Reflective
import Mathlib.Topology.Sheaves.AddCommGrpCat
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 底层加法层的正合性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.UnderlyingAdditiveSheafExactness

/-!
# 概形模的底层加法层

这里给出层上同调所用的概形模衔接构造，范围有限。它遵循
上游 Mathlib PR #36345 提议的接口，先忘掉模结构，
再将底层加法预层层化。所得函子
可加、忠实，且保持有限极限和所有余极限。

本文件依 Apache-2.0 许可证移植自 AINTLIB 的
`ForMathlib/SchemeModuleSheaf.lean`，并保留来源信息。
-/

open _root_.CategoryTheory Limits _root_.TopologicalSpace

universe u v u₁ u₂ u₃ v₁ v₂ v₃

private theorem preservesColimitsOfShape_of_reflector_comp
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {E : Type u₃} [Category.{v₃} E] (R : C ⥤ D) [Reflective R]
    {J : Type u} [Category.{v} J] (F : C ⥤ E)
    [PreservesColimitsOfShape J ((reflector R) ⋙ F)] [HasColimitsOfShape J D] :
    PreservesColimitsOfShape J F := by
  constructor
  intro K
  refine @preservesColimit_of_iso_diagram _ _ _ _ _ _ _ _ _
    (NatIso.hcomp (asIso (𝟙 K)) (asIso (reflectorAdjunction R).counit).symm).symm
      ⟨fun hc ↦ ⟨?_⟩⟩
  let hc₂ := colimit.isColimit (K ⋙ R)
  let ψ := IsColimit.uniqueUpToIso (isColimitOfPreserves (reflector R) hc₂) hc
  have φ := IsColimit.ofIsoColimit
    (isColimitOfPreserves (reflector R ⋙ F) hc₂)
    (Functor.mapCoconeMapCocone (H := reflector R) (H' := F)
      (colimit.cocone (K ⋙ R))).symm
  exact IsColimit.ofIsoColimit φ ((Cocone.functoriality _ F).mapIso ψ)

private theorem preservesColimitsOfSize_of_reflector_comp
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {E : Type u₃} [Category.{v₃} E] (R : C ⥤ D) [Reflective R]
    (F : C ⥤ E) [PreservesColimitsOfSize.{v, u} ((reflector R) ⋙ F)]
    [HasColimitsOfSize.{v, u} D] : PreservesColimitsOfSize.{v, u} F where
  preservesColimitsOfShape := preservesColimitsOfShape_of_reflector_comp R F

namespace ModuleSheaf

open _root_.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (M : X.Modules)

variable (X) in
/-- 概形模的底层加法层。 -/
@[simps!]
noncomputable def toSheaf : X.Modules ⥤ CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat :=
  SheafOfModules.toSheaf X.ringCatSheaf

instance : (ModuleSheaf.toSheaf X).Additive :=
  inferInstanceAs (SheafOfModules.toSheaf X.ringCatSheaf).Additive

instance : PreservesFiniteLimits (ModuleSheaf.toSheaf X) :=
  inferInstanceAs (PreservesFiniteLimits
    (SheafOfModules.toSheaf X.ringCatSheaf))

instance : (ModuleSheaf.toSheaf X).Faithful :=
  inferInstanceAs (SheafOfModules.toSheaf X.ringCatSheaf).Faithful

instance : PreservesColimitsOfSize.{v, u} (ModuleSheaf.toSheaf X) := by
  let : Reflective (toPresheafOfModules X) :=
    { L := PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)
      adj := PresheafOfModules.sheafificationAdjunction
        (𝟙 X.ringCatSheaf.obj) }
  have : PreservesColimitsOfSize.{v, u}
      (reflector (toPresheafOfModules X) ⋙ ModuleSheaf.toSheaf X) :=
    comp_preservesColimits (PresheafOfModules.toPresheaf
      X.ringCatSheaf.obj)
      (presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat)
  exact preservesColimitsOfSize_of_reflector_comp
    (toPresheafOfModules X) _

instance : PreservesColimits (ModuleSheaf.toSheaf X) where

/-- 概形模的底层加法层。 -/
noncomputable abbrev sheaf : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat :=
  (ModuleSheaf.toSheaf X).obj M

/-- 概形模态射对应的底层加法层态射。 -/
noncomputable abbrev Hom.sheafHom {M N : X.Modules} (f : M ⟶ N) :
    sheaf M ⟶ sheaf N :=
  (ModuleSheaf.toSheaf X).map f

end ModuleSheaf

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.UnderlyingAdditiveSheafExactness
