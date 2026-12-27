/-
源自 AINTLIB 的下列文件
  projects/ModularCurves/ModularCurves/ForMathlib/SchemeModuleQuasicoherent.lean
上游 AINTLIB 仓库采用 Apache 2.0 许可证。
本文件已作修改。
-/
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.OverGeneratorFiniteness
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 限制的生成截面 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.RestrictionGeneratingSections

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme.Modules

universe u

/-- 限制的生成截面给出相应的
切片景上的模的生成截面。 -/
noncomputable def generatingSectionsOverOfRestrict
    {X : Scheme.{u}} (M : X.Modules) (U : X.Opens)
    (G : (M.restrict U.ι).GeneratingSections) :
    (M.over U).GeneratingSections := by
  let N := M.restrict U.ι
  letI : (overEquiv U).inverse.IsEquivalence := by
    infer_instance
  let hPres : PreservesColimitsOfSize.{u, u} (overEquiv U).inverse := by
    infer_instance
  let G' := @SheafOfModules.GeneratingSections.map
    _ _ _ _ _ _ _ _ _ _ _ _ _ G (overEquiv U).inverse hPres
      (U.sheafOfModulesEquivOverInverseUnit X.ringCatSheaf).symm
  let e : M.over U ≅ (overEquiv U).inverse.obj N :=
    (overEquiv U).unitIso.app (M.over U) ≪≫
      (overEquiv U).inverse.mapIso ((overFunctorEquiv U).app M)
  exact (SheafOfModules.GeneratingSections.equivOfIso e).symm G'

/-- 由限制的有限个生成截面诱导的切片景上的生成截面
只有有限个。 -/
theorem generatingSectionsOverOfRestrict_isFiniteType
    {X : Scheme.{u}} (M : X.Modules) (U : X.Opens)
    (G : (M.restrict U.ι).GeneratingSections) [G.IsFiniteType] :
    (generatingSectionsOverOfRestrict M U G).IsFiniteType where
  finite := by
    change Finite G.I
    exact SheafOfModules.GeneratingSections.IsFiniteType.finite

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.RestrictionGeneratingSections
