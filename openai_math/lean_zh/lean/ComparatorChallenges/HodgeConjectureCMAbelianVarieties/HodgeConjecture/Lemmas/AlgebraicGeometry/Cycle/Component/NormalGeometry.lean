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
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Support
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.Dimension
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.DimensionFormula
import HodgeConjecture.Mathlib.CategoryTheory.ConcreteCategory.Notation
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

namespace OAI.AlgebraicGeometry.Cycle.ComponentNormal

open _root_.AlgebraicGeometry

/-!
# 循环分支的光滑几何

光滑复射影代数簇中一个点的约化闭包是整射影
概形。本文件记录了它的光滑点集稠密、它的光滑闭点集
稠密，并且可以选定一个光滑闭复点以及环境空间的平展
坐标。

若环境概形光滑且相对维数为 `d`，则泛点的余高度为
`p` 的分支的维数至多为 `d - p`。后续模块 `Smooth.CatenaryDimension` 将
这一上界加强为等式。这里仍未断言存在余维恰为 `p` 的
同时坐标标准形。
-/

noncomputable section

open _root_.CategoryTheory _root_.Topology _root_.TopologicalSpace

section

variable (X : Over (Spec ↧ℂ))

/-- 约化循环分支的光滑点集在 Zariski 拓扑下稠密。 -/
lemma dense_cycleComponent_smoothLocus
    [IsIntegral X.left] [Smooth X.hom] [_root_.OAI.AlgebraicGeometry.Foundations.ProjectiveSpaceIs.IsProjective X.hom] (x : X.left) :
    Dense
      ((_root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponentι X.left x ≫ X.hom).smoothLocus :
        Set (_root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponent X.left x)) :=
  (_root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponentι X.left x ≫ X.hom).dense_smoothLocus_of_perfectField

/-- 循环的整分支的光滑点集不可约。 -/
noncomputable instance cycleComponent_smoothLocus_irreducibleSpace
    [IsIntegral X.left] [Smooth X.hom] [_root_.OAI.AlgebraicGeometry.Foundations.ProjectiveSpaceIs.IsProjective X.hom] (x : X.left) :
    IrreducibleSpace
      (_root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponentι X.left x ≫ X.hom).smoothLocus := by
  obtain ⟨y, hy⟩ := (dense_cycleComponent_smoothLocus X x).nonempty
  let : Nonempty
      (_root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponentι X.left x ≫ X.hom).smoothLocus :=
    ⟨⟨y, hy⟩⟩
  exact
    (_root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponentι X.left x ≫ X.hom).smoothLocus.ι.isOpenEmbedding.irreducibleSpace

/-- 既光滑又闭的概形点在约化循环分支中稠密。 -/
lemma dense_cycleComponent_smooth_closedPoints
    [IsIntegral X.left] [Smooth X.hom] [_root_.OAI.AlgebraicGeometry.Foundations.ProjectiveSpaceIs.IsProjective X.hom] (x : X.left) :
    Dense
      (((_root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponentι X.left x ≫ X.hom).smoothLocus :
          Set (_root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponent X.left x)) ∩
        closedPoints (_root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponent X.left x)) := by
  let f := _root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponentι X.left x ≫ X.hom
  let : JacobsonSpace (_root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponent X.left x) :=
    LocallyOfFiniteType.jacobsonSpace f
  exact dense_iff_closure_eq.mpr ((JacobsonSpace.closure_inter_closedPoints_eq_closure
    f.smoothLocus.2.isLocallyClosed).trans
      (dense_iff_closure_eq.mp (dense_cycleComponent_smoothLocus X x)))

/-- 在光滑 `d` 维复代数簇中，余高度为 `p` 的点所对应的约化分支的
拓扑 Krull 维数至多为 `d - p`。 -/
lemma topologicalKrullDim_cycleComponent_le_sub
    [IsIntegral X.left] [Smooth X.hom]
    [_root_.OAI.AlgebraicGeometry.Foundations.ProjectiveSpaceIs.IsProjective X.hom] (x : X.left) {d p : ℕ}
    [SmoothOfRelativeDimension d X.hom] (hx : Order.coheight x = p) :
    topologicalKrullDim (_root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponent X.left x) ≤ d - p := by
  rw [_root_.OAI.AlgebraicGeometry.Cycle.ComponentDimension.topologicalKrullDim_cycleComponent]
  exact WithBot.coe_le_coe.mpr
    (_root_.OAI.AlgebraicGeometry.Smooth.DimensionFormula.SmoothOfRelativeDimension.height_le_sub_of_coheight_eq
      (f := X.hom) (d := d) x hx)

end

end

end OAI.AlgebraicGeometry.Cycle.ComponentNormal
