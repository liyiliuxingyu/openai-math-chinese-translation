/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.SingularClosedFiltration
import HodgeConjecture.Lemmas.AlgebraicGeometry.ClosedImmersion.SourceOpen
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.ClosedPointDimension
import Mathlib.RingTheory.DedekindDomain.Basic

namespace OAI.AlgebraicGeometry.Cycle.ComponentSmoothClosedLift

open _root_.AlgebraicGeometry

/-!
# 循环的整分支的光滑点集的闭提升

环境开集是奇异边界的第一个典范支撑的补集，
光滑点集闭嵌入其中。其相对维数恒为 `d-p`，这是由光滑性下的
等维性以及该整分支上闭点的余高度公式
共同推出的。
-/

noncomputable section

open _root_.CategoryTheory _root_.Topology _root_.TopologicalSpace

section

variable (X : Over (Spec ↧ℂ))
  [IsIntegral X.left] [Smooth X.hom] [_root_.OAI.AlgebraicGeometry.Foundations.ProjectiveSpaceIs.IsProjective X.hom] (x : X.left)

/-- 设 `X` 为 `ℂ` 上的光滑整射影概形，`x` 为概形点，`Z` 为其
在 `X` 中的约化闭包。这里给出 Zariski 开集 `X \ Z_sing`，即把
`Z` 的奇异点集视为 `X` 的闭子集后将其去掉所得的开集。 -/
def cycleComponentSmoothLocusAmbientOpen : X.left.Opens :=
  (_root_.OAI.AlgebraicGeometry.Cycle.ComponentSingularClosedFiltration.cycleComponentSingularAmbientClosedFiltration X x 0).compl

/-- 设 `X` 为 `ℂ` 上的光滑整射影概形，`x` 为概形点，`Z` 为其
在 `X` 中的约化闭包。这里给出开子概形 `X \ Z_sing` 及其
到 `Spec ℂ` 的结构态射，该态射由 `X` 的结构态射限制得到。 -/
abbrev cycleComponentSmoothLocusAmbientOpenOver : Over (Spec ↧ℂ) :=
  _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.openScheme X (cycleComponentSmoothLocusAmbientOpen X x)

instance cycleComponentSmoothLocusAmbientOpenOver_locallyOfFiniteType :
    LocallyOfFiniteType (cycleComponentSmoothLocusAmbientOpenOver X x).hom := by
  change LocallyOfFiniteType ((cycleComponentSmoothLocusAmbientOpen X x).ι ≫ X.hom)
  infer_instance

instance cycleComponentSmoothLocusAmbientOpenInclusion_isImmersion :
    IsImmersion
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.openInclusion X (cycleComponentSmoothLocusAmbientOpen X x)).left := by
  change IsImmersion (cycleComponentSmoothLocusAmbientOpen X x).ι
  infer_instance

/-- 设 `X` 为 `ℂ` 上的光滑整射影概形，`x` 为概形点，`Z` 为其
在 `X` 中的约化闭包。光滑点集 `Z_reg` 在 `X \ Z_sing` 中是闭的。这里给出它
到该开子概形的闭浸入，此浸入通过限制包含映射 `Z → X` 得到。 -/
def cycleComponentSmoothLocusClosedLift :
    (_root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponentι X.left x ≫ X.hom).smoothLocus.toScheme ⟶
      (cycleComponentSmoothLocusAmbientOpen X x).toScheme :=
  _root_.OAI.AlgebraicGeometry.ClosedImmersion.SourceOpen.closedImmersionSourceOpenLift (_root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponentι X.left x) (_root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponentι X.left x ≫ X.hom).smoothLocus

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
instance cycleComponentSmoothLocusClosedLift_isClosedImmersion :
    IsClosedImmersion (cycleComponentSmoothLocusClosedLift X x) := by
  dsimp [cycleComponentSmoothLocusClosedLift]
  infer_instance

omit [IsIntegral X.left] [Smooth X.hom] in
@[reassoc (attr := simp)]
theorem cycleComponentSmoothLocusClosedLift_ι :
    cycleComponentSmoothLocusClosedLift X x ≫ (cycleComponentSmoothLocusAmbientOpen X x).ι =
      (_root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponentι X.left x ≫ X.hom).smoothLocus.ι ≫ _root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponentι X.left x :=
  _root_.OAI.AlgebraicGeometry.ClosedImmersion.SourceOpen.closedImmersionSourceOpenLift_ι _ _

/-- 设 `X` 为 `ℂ` 上的光滑整射影概形，`x` 为概形点，`Z` 为其
在 `X` 中的约化闭包。这里将闭浸入 `Z_reg → X \ Z_sing` 视为
`ℂ` 上的概形态射，两个结构态射均由 `X` 的结构态射诱导。 -/
def cycleComponentSmoothLocusClosedLiftOver :
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.cycleComponentSmoothLocusOver X x ⟶
      cycleComponentSmoothLocusAmbientOpenOver X x :=
  Over.homMk (cycleComponentSmoothLocusClosedLift X x) (by
    change cycleComponentSmoothLocusClosedLift X x ≫
      ((cycleComponentSmoothLocusAmbientOpen X x).ι ≫ X.hom) =
        ((_root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponentι X.left x ≫ X.hom).smoothLocus.ι ≫
          _root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponentι X.left x) ≫ X.hom
    rw [← Category.assoc, cycleComponentSmoothLocusClosedLift_ι])

instance cycleComponentSmoothLocusClosedLiftOver_isClosedImmersion :
    IsClosedImmersion (cycleComponentSmoothLocusClosedLiftOver X x).left := by
  change IsClosedImmersion (cycleComponentSmoothLocusClosedLift X x)
  infer_instance

variable {d p : ℕ} [SmoothOfRelativeDimension d X.hom]

/-- 环境开集保留了原有的光滑相对维数。这里让这些实例对
`d` 保持一般性。实例通过类型类解析查找，若将其限定为 `dim X.left`，
则能够匹配它们的情形就会减少。 -/
instance cycleComponentSmoothLocusAmbientOpen_smoothOfRelativeDimension :
    SmoothOfRelativeDimension d ((cycleComponentSmoothLocusAmbientOpen X x).ι ≫ X.hom) := by
  simpa only [Nat.zero_add] using smoothOfRelativeDimension_comp 0 d
    (cycleComponentSmoothLocusAmbientOpen X x).ι X.hom

instance cycleComponentSmoothLocusAmbientOpenOver_smoothOfRelativeDimension :
    SmoothOfRelativeDimension d (cycleComponentSmoothLocusAmbientOpenOver X x).hom := by
  change SmoothOfRelativeDimension d
    ((cycleComponentSmoothLocusAmbientOpen X x).ι ≫ X.hom)
  infer_instance

namespace ComplexPoint

/-- 设 `X` 为 `ℂ` 上的光滑整射影概形，`x` 为概形点，`Z` 为其
在 `X` 中的约化闭包。这里将 `Z(ℂ)` 视为解析空间 `X(ℂ)` 的闭子集，
即底层概形点位于 `Z` 中的全体复点。 -/
def _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.cycleComponentAnalyticClosedSupport : Closeds (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X) :=
  ⟨_root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponentSupport X x, _root_.OAI.AlgebraicGeometry.Cycle.SupportEq.isClosed_cycleComponentSupport X x⟩

end ComplexPoint
end

end

end OAI.AlgebraicGeometry.Cycle.ComponentSmoothClosedLift
