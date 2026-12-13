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
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.Basic.Complex.Basic

import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.Dimension
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.SmoothCoordinates
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.DimensionFormula
import HodgeConjecture.Mathlib.AlgebraicGeometry.GenericPoint
import HodgeConjecture.Mathlib.CategoryTheory.ConcreteCategory.Notation
import Mathlib.RingTheory.Unramified.LocalStructure

namespace OAI.AlgebraicGeometry.Smooth.PointwiseDimension

open _root_.AlgebraicGeometry
open _root_.RingHom

/-!
# 光滑复概形的逐点维数

本文件证明光滑整复概形的泛点与闭点处的
逐点维数公式，还证明了在相对维数为零、
一或二时该公式在每个点处均成立。证明借助仿射标准光滑邻域
以及平展坐标下的极大理想。

相对维数大于二时，尚需证明的交换代数命题是域上多项式环中
任意素理想的维数公式。Mathlib 目前已证明
多项式环中极大理想的高度公式及整体 Krull 维数公式，尚未证明任意素理想的
这一链状性公式。
-/

noncomputable section

open _root_.CategoryTheory _root_.Topology _root_.TopologicalSpace

namespace RingHom
open _root_.RingHom

/-- 相对维数为 `d` 的标准光滑复代数的每个极大理想的
高度均为 `d`。 -/
lemma IsStandardSmoothOfRelativeDimension.height_eq_of_isMaximal
    {S : Type*} [CommRing S] {f : ℂ →+* S} {d : ℕ}
    (hf : f.IsStandardSmoothOfRelativeDimension d) (P : Ideal S) [P.IsMaximal] :
    P.height = d := by
  obtain ⟨g, _, hg⟩ := hf.exists_etale_mvPolynomial
  let : Algebra (MvPolynomial (Fin d) ℂ) S := g.toAlgebra
  let : Algebra.Etale (MvPolynomial (Fin d) ℂ) S :=
    RingHom.etale_algebraMap.mp hg
  have hfiniteType : (algebraMap (MvPolynomial (Fin d) ℂ) S).FiniteType :=
    RingHom.finiteType_algebraMap.mpr inferInstance
  have hunder : (P.under (MvPolynomial (Fin d) ℂ)).IsMaximal :=
    (_root_.OAI.Algebra.RingTheory.SmoothKrullDimension.RingHom.FiniteType.isMaximal_comap_of_isJacobsonRing hfiniteType) P
  rw [_root_.OAI.Algebra.RingTheory.SmoothKrullDimension.QuasiFinite.height_eq_height_under (R := MvPolynomial (Fin d) ℂ)]
  exact _root_.OAI.Algebra.RingTheory.SmoothKrullDimension.MvPolynomial.height_eq_fin_of_isMaximal ℂ d
    (P.under (MvPolynomial (Fin d) ℂ))

end RingHom

section

/-- 在仿射表示下，与概形点对应的素理想的高度等于
该点的余高度。 -/
lemma IsAffineOpen.primeIdealOf_height_eq_coheight {X : Scheme} {U : X.Opens}
    (hU : IsAffineOpen U) (x : U.toScheme) :
    (hU.primeIdealOf x).asIdeal.height = Order.coheight x := by
  calc
    (hU.isoSpec.hom x : Spec ↧Γ(X, U)).asIdeal.height =
        Order.coheight (hU.isoSpec.hom x) :=
      idealHeight_eq_coheight ↧Γ(X, U) (hU.isoSpec.hom x)
    _ = Order.coheight x := coheight_eq_of_isOpenImmersion hU.isoSpec.hom

variable {X : Scheme} {f : X ⟶ Spec ↧ℂ} {d : ℕ}

/-- 相对维数为 `d` 的非空光滑整复概形的整体序理论 Krull
维数恰为 `d`。 -/
lemma SmoothOfRelativeDimension.orderKrullDim_eq_complex [IsIntegral X]
    [SmoothOfRelativeDimension d f] : Order.krullDim X = d := by
  apply le_antisymm
    (_root_.OAI.AlgebraicGeometry.Smooth.DimensionFormula.SmoothOfRelativeDimension.orderKrullDim_le_complex (f := f) (d := d))
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨U, hU, hxU, hsmooth⟩ :=
    _root_.OAI.AlgebraicGeometry.ComplexPoint.SmoothCoordinates.SmoothOfRelativeDimension.exists_affine_isStandardSmoothOfRelativeDimension
      (d := d) f x
  let : Nonempty U := ⟨⟨x, hxU⟩⟩
  have hUdim : Order.krullDim U = d := by
    rw [_root_.OAI.AlgebraicGeometry.Smooth.DimensionFormula.orderKrullDim_affineOpen_eq_ringKrullDim U hU]
    exact (_root_.OAI.Algebra.RingTheory.SmoothKrullDimension.RingHom.IsStandardSmoothOfRelativeDimension.ringKrullDim_eq_complex (_root_.OAI.AlgebraicGeometry.ComplexPoint.SmoothCoordinates.algebraMap_isStandardSmoothOfRelativeDimension
      (d := d) (Over.mk f) hsmooth))
  rw [← hUdim, ← _root_.OAI.AlgebraicGeometry.Cycle.ComponentDimension.Scheme.topologicalKrullDim_eq_orderKrullDim U.toScheme,
    ← _root_.OAI.AlgebraicGeometry.Cycle.ComponentDimension.Scheme.topologicalKrullDim_eq_orderKrullDim X]
  exact U.ι.isOpenEmbedding.isInducing.topologicalKrullDim_le

/-- 逐点维数公式在光滑整复概形的每个闭点处
均成立。 -/
lemma SmoothOfRelativeDimension.height_add_coheight_eq_of_isClosed [IsIntegral X]
    [SmoothOfRelativeDimension d f] (x : X) (hx : IsClosed {x}) :
    Order.height x + Order.coheight x = d := by
  have hmin : IsMin x := by
    intro y hy
    have hy' : y ∈ closure {x} := by
      rwa [← specializes_iff_mem_closure, ← Scheme.le_iff_specializes]
    rw [hx.closure_eq] at hy'
    exact (Set.mem_singleton_iff.mp hy').ge
  have hheight : Order.height x = 0 := Order.IsMin.height_eq_zero hmin
  obtain ⟨U, hU, hxU, hsmooth⟩ :=
    _root_.OAI.AlgebraicGeometry.ComplexPoint.SmoothCoordinates.SmoothOfRelativeDimension.exists_affine_isStandardSmoothOfRelativeDimension
      (d := d) f x
  let y : U.toScheme := ⟨x, hxU⟩
  let P : Ideal Γ(X, U) := (hU.primeIdealOf y).asIdeal
  let : P.IsMaximal := hU.primeIdealOf_isMaximal_of_isClosed y hx
  have hP : P.height = d :=
    (_root_.OAI.AlgebraicGeometry.Smooth.PointwiseDimension.RingHom.IsStandardSmoothOfRelativeDimension.height_eq_of_isMaximal (_root_.OAI.AlgebraicGeometry.ComplexPoint.SmoothCoordinates.algebraMap_isStandardSmoothOfRelativeDimension
      (d := d) (Over.mk f) hsmooth)) P
  have hcoheight : Order.coheight x = d := by
    calc
      Order.coheight x = Order.coheight y := coheight_eq_of_isOpenImmersion (x := y) U.ι
      _ = P.height := ((_root_.OAI.AlgebraicGeometry.Smooth.PointwiseDimension.IsAffineOpen.primeIdealOf_height_eq_coheight hU) y).symm
      _ = d := hP
  rw [hheight, hcoheight, zero_add]

end

end

end OAI.AlgebraicGeometry.Smooth.PointwiseDimension
