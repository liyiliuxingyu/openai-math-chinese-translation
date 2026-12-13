/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

import HodgeConjecture.Definitions.AlgebraicGeometry.Cycle.Support

import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Locus
import HodgeConjecture.Mathlib.CategoryTheory.ConcreteCategory.Notation
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Basic
import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

namespace OAI.AlgebraicGeometry.Cycle.SupportEq

open _root_.AlgebraicGeometry

/-!
# 代数循环的几何支撑

以下引理涉及下列模块中的定义
`HodgeConjecture.Definitions.AlgebraicGeometry.Cycle.Support`。
-/

/-! ### 仅用于证明的构造 -/

noncomputable section
open _root_.CategoryTheory _root_.Topology _root_.TopologicalSpace
section
variable (X : Over (Spec ↧ℂ))

@[simp]
lemma range_cycleComponentι (X : Scheme) (x : X) :
    Set.range (_root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponentι X x) = closure {x} := by
  change Set.range
    ((Scheme.IdealSheafData.vanishingIdeal
      (X := X) ⟨closure {x}, isClosed_closure⟩).subschemeι) = closure {x}
  rw [Scheme.IdealSheafData.range_subschemeι]
  rfl

end
end

noncomputable section

open _root_.CategoryTheory _root_.Topology _root_.TopologicalSpace

section

variable (X : Over (Spec ↧ℂ))

/-- 复点的核就是其底层概形点的闭包的
消失理想。 -/
private lemma complexPoint_ker_eq_vanishingIdeal_closure
    {X : Over (Spec ↧ℂ)}
    (z : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X) :
    z.left.ker = Scheme.IdealSheafData.vanishingIdeal
      ⟨closure {z.underlying}, isClosed_closure⟩ := by
  let f : Spec ↧ℂ ⟶ X.left := z.left
  have hrange : Set.range f = {z.underlying} := by
    ext y
    constructor
    · rintro ⟨s, rfl⟩
      have hs : s = IsLocalRing.closedPoint ℂ := Subsingleton.elim _ _
      subst s
      rfl
    · intro hy
      rw [Set.mem_singleton_iff] at hy
      subst y
      exact ⟨IsLocalRing.closedPoint ℂ, rfl⟩
  have h := Scheme.IdealSheafData.map_vanishingIdeal f
    (⊤ : TopologicalSpace.Closeds (Spec ↧ℂ))
  rw [Scheme.IdealSheafData.vanishingIdeal_top, Scheme.nilradical_eq_bot,
    Scheme.IdealSheafData.map_bot] at h
  have himage : f '' (↑(⊤ : TopologicalSpace.Closeds (Spec ↧ℂ)) :
      Set (Spec ↧ℂ)) = {z.underlying} := by
    simpa only [TopologicalSpace.Closeds.coe_top, Set.image_univ] using hrange
  rwa [himage] at h

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- 位于某分支支撑内的复点将该分支的定义理想
映为零。 -/
lemma cycleComponent_vanishingIdeal_le_complexPoint_ker
    [IsIntegral X.left] [Smooth X.hom] [_root_.OAI.AlgebraicGeometry.Foundations.ProjectiveSpaceIs.IsProjective X.hom] (x : X.left)
    (z : (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X)) (hz : z.underlying ∈ closure {x}) :
    (_root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponentι X.left x).ker ≤ z.left.ker := by
  unfold _root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponentι
  rw [Scheme.IdealSheafData.ker_subschemeι]
  rw [complexPoint_ker_eq_vanishingIdeal_closure z]
  apply Scheme.IdealSheafData.vanishingIdeal_antimono
  exact closure_minimal (Set.singleton_subset_iff.mpr hz) isClosed_closure

/-- 循环分支的典范包含映射在复点集上诱导的映射。 -/
def cycleComponentMap
    [IsIntegral X.left] [Smooth X.hom] [_root_.OAI.AlgebraicGeometry.Foundations.ProjectiveSpaceIs.IsProjective X.hom] (x : X.left) :
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint (Over.mk (_root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponentι X.left x ≫ X.hom)) → (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X) :=
  _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map (Over.homMk (_root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponentι X.left x) rfl)

/-- 将分支支撑中的一个复点提升为该约化闭分支上的复点。 -/
def cycleComponentComplexPointLift
    [IsIntegral X.left] [Smooth X.hom] [_root_.OAI.AlgebraicGeometry.Foundations.ProjectiveSpaceIs.IsProjective X.hom] (x : X.left)
    (z : (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X)) (hz : z ∈ _root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponentSupport X x) :
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint (Over.mk (_root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponentι X.left x ≫ X.hom)) :=
  have hz' : z.underlying ∈ closure {x} := hz
  Over.homMk (IsClosedImmersion.lift (_root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponentι X.left x) z.left
      (cycleComponent_vanishingIdeal_le_complexPoint_ker X x z hz')) (by
    change _ ≫ (_root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponentι X.left x ≫ X.hom) = 𝟙 _
    rw [← Category.assoc, IsClosedImmersion.lift_fac]
    exact Over.w z)

@[simp]
lemma cycleComponentMap_lift
    [IsIntegral X.left] [Smooth X.hom] [_root_.OAI.AlgebraicGeometry.Foundations.ProjectiveSpaceIs.IsProjective X.hom] (x : X.left)
    (z : (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X)) (hz : z ∈ _root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponentSupport X x) :
    cycleComponentMap X x (cycleComponentComplexPointLift X x z hz) = z :=
  Over.OverMorphism.ext (IsClosedImmersion.lift_fac (_root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponentι X.left x) z.left _)

/-- 约化循环分支的光滑点集中的解析复点。 -/
def cycleComponentSmoothAnalyticLocus
    [IsIntegral X.left] [Smooth X.hom] [_root_.OAI.AlgebraicGeometry.Foundations.ProjectiveSpaceIs.IsProjective X.hom] (x : X.left) :
    Set (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint (Over.mk (_root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponentι X.left x ≫ X.hom))) :=
  _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.overOpen
    (_root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponentι X.left x ≫ X.hom).smoothLocus

/-- 循环分支的光滑点集在环境解析空间中的像。 -/
def cycleComponentSmoothSupport
    [IsIntegral X.left] [Smooth X.hom]
    [_root_.OAI.AlgebraicGeometry.Foundations.ProjectiveSpaceIs.IsProjective X.hom] (x : X.left) : Set (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X) :=
  cycleComponentMap X x '' cycleComponentSmoothAnalyticLocus X x

end

end

noncomputable section

open _root_.CategoryTheory _root_.Topology _root_.TopologicalSpace

section

variable (X : Over (Spec ↧ℂ))

/-- 复射影代数簇中一个点的约化闭包是诺特概形。

将其写为 `def`，是因为分支本身并不能确定
射影性假设所针对的结构态射。 -/
theorem cycleComponent_isNoetherian
    [IsIntegral X.left] [Smooth X.hom] [_root_.OAI.AlgebraicGeometry.Foundations.ProjectiveSpaceIs.IsProjective X.hom] (x : X.left) :
    IsNoetherian (_root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponent X.left x) :=
  @_root_.OAI.AlgebraicGeometry.ComplexPoint.BasicNe.isNoetherian_of_isProjective (Over.mk (_root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponentι X.left x ≫ X.hom))
    (_root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponent_projective X x)

/-- 循环的整分支的光滑点集是光滑复概形。 -/
theorem cycleComponent_smoothLocus_smooth
    [IsIntegral X.left] [Smooth X.hom] [_root_.OAI.AlgebraicGeometry.Foundations.ProjectiveSpaceIs.IsProjective X.hom] (x : X.left) :
    Smooth
      ((_root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponentι X.left x ≫ X.hom).smoothLocus.ι ≫
        (_root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponentι X.left x ≫ X.hom)) :=
  (_root_.OAI.AlgebraicGeometry.Smooth.Locus.Scheme.Hom.smooth_restrict_smoothLocus (_root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponentι X.left x ≫ X.hom))

/-- 位于 Zariski 闭子集上方的复点构成解析拓扑下的闭集。 -/
lemma isClosed_complexPoint_underlying_preimage
    [IsIntegral X.left] [Smooth X.hom] [_root_.OAI.AlgebraicGeometry.Foundations.ProjectiveSpaceIs.IsProjective X.hom]
    (Z : TopologicalSpace.Closeds X.left) :
    IsClosed ((@_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.underlying ℂ _ _ X) ⁻¹'
      (Z : Set X.left)) := by
  rw [← isOpen_compl_iff]
  let U : X.left.Opens := ⟨(Z : Set X.left)ᶜ,
    isOpen_compl_iff.mpr Z.2⟩
  exact _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.isOpen_overOpen (X := X) U

lemma isClosed_cycleComponentSupport
    [IsIntegral X.left] [Smooth X.hom] [_root_.OAI.AlgebraicGeometry.Foundations.ProjectiveSpaceIs.IsProjective X.hom] (x : X.left) :
    IsClosed (_root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponentSupport X x) :=
  isClosed_complexPoint_underlying_preimage X
    ⟨closure {x}, isClosed_closure⟩

end

end

end OAI.AlgebraicGeometry.Cycle.SupportEq
