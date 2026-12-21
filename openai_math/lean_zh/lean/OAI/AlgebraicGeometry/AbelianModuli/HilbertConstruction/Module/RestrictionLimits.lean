/-
源自 AINTLIB 中的文件
  projects/ModularCurves/ModularCurves/ForMathlib/SchemeModuleRestrictLimits.lean
上游 AINTLIB 仓库采用 Apache 2.0 许可证。
本文件已作修改。
-/
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import Mathlib.AlgebraicGeometry.Modules.Sheaf
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 限制与极限 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Module.RestrictionLimits

noncomputable section

/-!
# 概形模的极限与限制

沿开浸入限制模保持极限。这是在仿射局部对拟凝聚模进行
构造以及对可逆层进行下降时，
共同用到的范畴论结果。
-/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme.Modules

universe u

private theorem presheafPushforward_preservesLimits
    {C D : Type u} [Category.{u} C] [Category.{u} D]
    {F : C ⥤ D} {R : Dᵒᵖ ⥤ RingCat.{u}} {S : Cᵒᵖ ⥤ RingCat.{u}}
    (φ : S ⟶ F.op ⋙ R) :
    PreservesLimits (PresheafOfModules.pushforward.{u} φ) := by
  constructor
  intro J _
  constructor
  intro K
  constructor
  intro c hc
  refine ⟨PresheafOfModules.evaluationJointlyReflectsLimits _ _ (fun X => ?_)⟩
  let E := PresheafOfModules.evaluation R (F.op.obj X) ⋙
    ModuleCat.restrictScalars (φ.app X).hom
  exact isLimitOfPreserves E hc

private theorem sheafPushforward_preservesLimits
    {C D : Type u} [Category.{u} C] [Category.{u} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {F : C ⥤ D} [Functor.IsContinuous F J K]
    {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}}
    (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R) :
    PreservesLimits (SheafOfModules.pushforward.{u} φ) := by
  let : PreservesLimits
      (SheafOfModules.pushforward.{u} φ ⋙ SheafOfModules.forget S) := by
    change PreservesLimits (SheafOfModules.forget R ⋙
      PresheafOfModules.pushforward φ.hom)
    let : PreservesLimits (PresheafOfModules.pushforward φ.hom) :=
      presheafPushforward_preservesLimits φ.hom
    exact comp_preservesLimits _ _
  exact preservesLimits_of_reflects_of_preserves
    (SheafOfModules.pushforward φ) (SheafOfModules.forget S)

/-- 沿开浸入限制概形模保持所有极限。 -/
theorem moduleRestrictFunctor_preservesLimits
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] :
    PreservesLimits (restrictFunctor f) := by
  dsimp only [restrictFunctor]
  apply sheafPushforward_preservesLimits

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Module.RestrictionLimits
