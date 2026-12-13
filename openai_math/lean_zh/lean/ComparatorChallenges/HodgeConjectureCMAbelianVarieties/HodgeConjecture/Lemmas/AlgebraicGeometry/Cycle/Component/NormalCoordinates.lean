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
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.SmoothCoordinates

import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.Dimension
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.DimensionFormula
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.PointwiseDimension
import HodgeConjecture.Mathlib.AlgebraicGeometry.GenericPoint
import HodgeConjecture.Mathlib.CategoryTheory.ConcreteCategory.Notation
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.NormalGeometry

namespace OAI.AlgebraicGeometry.Cycle.ComponentNormalCoordinates

open _root_.AlgebraicGeometry
open _root_.RingHom

/-!
# 低维循环分支上的精确局部坐标

本文件在逐点维数公式适用的情形下，证明关于约化循环分支的精确维数
及局部坐标的命题。这些情形包括任意光滑复代数簇中的零维或一维分支，
以及环境空间的相对维数至多为二时的全部分支。

局部坐标定义在该分支的光滑点集上，坐标数恰为
该分支的维数。辅助库证明了任意维数下的链状性公式
及其推出的各分支的整体维数。若要推广该坐标构造，仍需
一个局部结果来说明分支的每个闭点都具有相应的余高度，
这是另一个命题。
-/

noncomputable section

open _root_.CategoryTheory _root_.Topology _root_.TopologicalSpace

namespace RingHom
open _root_.RingHom

/-- 标准光滑环同态对某一相对维数是标准光滑的。 -/
lemma IsStandardSmooth.exists_isStandardSmoothOfRelativeDimension
    {R S : Type*} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : f.IsStandardSmooth) :
    ∃ n, f.IsStandardSmoothOfRelativeDimension n := by
  let : Algebra R S := f.toAlgebra
  obtain ⟨ι, σ, hσ, hι, ⟨P⟩⟩ := hf.out
  refine ⟨P.dimension, ?_⟩
  exact ⟨ι, σ, hσ, hι, P, rfl⟩

end RingHom

section

attribute [local instance] _root_.OAI.AlgebraicGeometry.Over.Basic.overSpecAlgebra

section SchemeGeometry

variable {X : Scheme} {f : X ⟶ Spec ↧ℂ} {d p : ℕ}

/-- 光滑整 `d` 维复代数簇的闭点的余高度为 `d`。 -/
lemma SmoothOfRelativeDimension.coheight_eq_dimension_of_isClosed
    [IsIntegral X] [SmoothOfRelativeDimension d f] (x : X) (hx : IsClosed {x}) :
    Order.coheight x = d := by
  have hxmin : IsMin x := by
    intro y hy
    have hy' : y ∈ closure {x} := by
      rw [← specializes_iff_mem_closure, ← Scheme.le_iff_specializes]
      exact hy
    rw [hx.closure_eq] at hy'
    exact (Set.mem_singleton_iff.mp hy').ge
  have h := _root_.OAI.AlgebraicGeometry.Smooth.PointwiseDimension.SmoothOfRelativeDimension.height_add_coheight_eq_of_isClosed
    (f := f) (d := d) x hx
  rw [Order.IsMin.height_eq_zero hxmin, zero_add] at h
  exact h

end SchemeGeometry

variable (X : Over (Spec ↧ℂ)) {d p : ℕ}

namespace CycleComponentSeparateLocalCoordinates

/-- 一组精确坐标所对应的约化循环分支的光滑点集。 -/
abbrev componentSmoothLocus
    (X : Over (Spec ↧ℂ)) [Smooth X.hom]
    [_root_.OAI.AlgebraicGeometry.Foundations.ProjectiveSpaceIs.IsProjective X.hom] (x : X.left) :=
  (_root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponentι X.left x ≫ X.hom).smoothLocus

/-- 将分支的光滑点集封装为复数域上的概形。 -/
abbrev componentSmoothScheme
    (X : Over (Spec ↧ℂ)) [Smooth X.hom]
    [_root_.OAI.AlgebraicGeometry.Foundations.ProjectiveSpaceIs.IsProjective X.hom] (x : X.left) : Over (Spec ↧ℂ) :=
  Over.mk ((componentSmoothLocus X x).ι ≫ _root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponentι X.left x ≫ X.hom)

end CycleComponentSeparateLocalCoordinates

/-- 设 `X` 是维数为 `d` 的 `ℂ` 上光滑整射影概形，`Z` 是
概形点 `x ∈ X` 的约化闭包。此结构记录了 `Z` 的光滑点集中的
一个复点、该点在光滑点集内的一个带有到 `𝔸^n_ℂ` 的平展映射的仿射邻域，
以及独立选取的 `X` 在像点处具有 `d` 个坐标的平展坐标图。它还记录了
`Z` 中所选的点是闭点这一事实。 -/
structure CycleComponentSeparateLocalCoordinates
    [IsIntegral X.left] [Smooth X.hom]
    [_root_.OAI.AlgebraicGeometry.Foundations.ProjectiveSpaceIs.IsProjective X.hom] (x : X.left) (d n : ℕ)
    [SmoothOfRelativeDimension d X.hom] where
  /-- 约化分支上的一个复点。 -/
  point : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint (Over.mk (_root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponentι X.left x ≫ X.hom))
  /-- 该点属于分支的光滑点集。 -/
  point_mem_smoothLocus : point.underlying ∈
    (_root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponentι X.left x ≫ X.hom).smoothLocus
  /-- 底层概形点在该分支中为闭点。 -/
  point_isClosed : IsClosed {point.underlying}
  /-- 分支的光滑点集中的一个仿射邻域。 -/
  componentNeighborhood :
    (_root_.OAI.AlgebraicGeometry.Cycle.ComponentNormalCoordinates.CycleComponentSeparateLocalCoordinates.componentSmoothScheme
      (X := X) (x := x)).left.Opens
  /-- 该分支邻域是仿射的。 -/
  componentNeighborhood_isAffine : IsAffineOpen componentNeighborhood
  /-- 所选的点属于该分支邻域。 -/
  point_mem_componentNeighborhood :
    (⟨point.underlying, point_mem_smoothLocus⟩ :
      (_root_.OAI.AlgebraicGeometry.Cycle.ComponentNormalCoordinates.CycleComponentSeparateLocalCoordinates.componentSmoothScheme
        (X := X) (x := x)).left) ∈
        componentNeighborhood
  /-- 一个恰有 `n` 个分支坐标的复代数
  平展坐标同态。 -/
  componentCoordinateAlgHom : MvPolynomial (Fin n) ℂ →ₐ[ℂ]
    Γ((_root_.OAI.AlgebraicGeometry.Cycle.ComponentNormalCoordinates.CycleComponentSeparateLocalCoordinates.componentSmoothScheme
      (X := X) (x := x)).left, componentNeighborhood)
  /-- 分支坐标同态是平展的。 -/
  componentCoordinateAlgHom_etale : componentCoordinateAlgHom.toRingHom.Etale
  /-- 在 `d` 维环境代数簇上独立选取的平展坐标。 -/
  ambientCoordinates : _root_.OAI.AlgebraicGeometry.ComplexPoint.SmoothCoordinates.LocalEtaleCoordinates X d
    (_root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponentι X.left x point.underlying)

end

end

end OAI.AlgebraicGeometry.Cycle.ComponentNormalCoordinates
