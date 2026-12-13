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
import HodgeConjecture.Lemmas.Topology.Dimension.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.Basic.Complex.Basic

import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.Dimension
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.SmoothCoordinates
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.DimensionFormula
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.PointwiseDimension
import HodgeConjecture.Mathlib.CategoryTheory.ConcreteCategory.Notation

namespace OAI.AlgebraicGeometry.Smooth.Equidimensional

open _root_.AlgebraicGeometry

/-!
# 光滑整复概形是等维的

到 `Spec ℂ` 的光滑态射在每一点附近都是具有*某个*相对维数的标准光滑态射，
但类型类 `SmoothOfRelativeDimension` 要求同一维数处处适用。本文件证明，
对整概形而言，这样的维数确实存在，且等于 `dim X`。

证明利用了仿射坐标图的相对维数等于其截面环的 Krull 维数，
以及不可约空间的任意两个非空开集都相交这两个事实。将一个坐标图缩小到
另一个坐标图内的基本开集，即可比较两者的维数。分别沿两个方向作此比较，
便知二者相等。一旦知道存在处处适用的同一相对维数，整体公式
`SmoothOfRelativeDimension.orderKrullDim_eq_complex` 就表明它等于 `dim X`。

于是借助所得实例，就可在光滑整复概形上的构造中省去
相对维数参数，直接从概形恢复该维数。
-/

noncomputable section

open _root_.CategoryTheory _root_.Topology _root_.TopologicalSpace

section

variable {X : Scheme} (f : X ⟶ Spec ↧ℂ)

/-- 标准光滑环同态具有某个使它标准光滑的相对维数，该维数可从任意
浸没表示中读出。 -/
lemma RingHom.IsStandardSmooth.exists_isStandardSmoothOfRelativeDimension {R S : Type*}
    [CommRing R] [CommRing S] {φ : R →+* S} (h : φ.IsStandardSmooth) :
    ∃ n : ℕ, φ.IsStandardSmoothOfRelativeDimension n := by
  let := φ.toAlgebra
  obtain ⟨ι, σ, _, _, ⟨P⟩⟩ := h
  exact ⟨P.dimension, P.isStandardSmoothOfRelativeDimension rfl⟩

/-- 将仿射坐标图缩小到基本开集不改变相对维数，因为基本开集上的截面环
是将坐标图上的截面环对相应元素作局部化所得的环。 -/
lemma isStandardSmoothOfRelativeDimension_appLE_basicOpen {U : X.Opens} {n : ℕ}
    (hU : IsAffineOpen U) (g : Γ(X, U))
    (h : (f.appLE ⊤ U (by simp)).hom.IsStandardSmoothOfRelativeDimension n) :
    (f.appLE ⊤ (X.basicOpen g) (by simp)).hom.IsStandardSmoothOfRelativeDimension n := by
  have hloc := hU.isLocalization_basicOpen g
  have key :=
    (RingHom.isStandardSmoothOfRelativeDimension_stableUnderCompositionWithLocalizationAway n).2
      Γ(X, X.basicOpen g) g (f.appLE ⊤ U (by simp)).hom h
  have hcomp : (f.appLE ⊤ (X.basicOpen g) (by simp)).hom =
      (algebraMap Γ(X, U) Γ(X, X.basicOpen g)).comp (f.appLE ⊤ U (by simp)).hom := by
    have := f.appLE_map (U := ⊤) (V := U) (V' := X.basicOpen g) (by simp)
      (homOfLE (X.basicOpen_le g)).op
    rw [← this]
    rfl
  rwa [hcomp]

/-- 若在一个非空仿射坐标图上，结构态射是相对维数为
`n` 的标准光滑态射，则该坐标图的 Krull 维数为 `n`。 -/
lemma orderKrullDim_eq_of_isStandardSmoothOfRelativeDimension {U : X.Opens} {n : ℕ}
    (hU : IsAffineOpen U) [Nonempty U]
    (h : (f.appLE ⊤ U (by simp)).hom.IsStandardSmoothOfRelativeDimension n) :
    Order.krullDim U = n := by
  rw [_root_.OAI.AlgebraicGeometry.Smooth.DimensionFormula.orderKrullDim_affineOpen_eq_ringKrullDim U hU]
  exact (_root_.OAI.Algebra.RingTheory.SmoothKrullDimension.RingHom.IsStandardSmoothOfRelativeDimension.ringKrullDim_eq_complex (_root_.OAI.AlgebraicGeometry.ComplexPoint.SmoothCoordinates.algebraMap_isStandardSmoothOfRelativeDimension (Over.mk f) h))

/-- 开子概形的 Krull 维数不超过环境概形的 Krull 维数。 -/
lemma orderKrullDim_mono {U V : X.Opens} (h : U ≤ V) : Order.krullDim U ≤ Order.krullDim V := by
  rw [← _root_.OAI.AlgebraicGeometry.Cycle.ComponentDimension.Scheme.topologicalKrullDim_eq_orderKrullDim U.toScheme,
    ← _root_.OAI.AlgebraicGeometry.Cycle.ComponentDimension.Scheme.topologicalKrullDim_eq_orderKrullDim V.toScheme]
  exact (Topology.IsEmbedding.inclusion h).isInducing.topologicalKrullDim_le

/-- 证明与坐标图选择无关的一个方向。给定属于两个坐标图的一个点，
将第一个坐标图缩小为包含于第二个坐标图的基本开集。 -/
lemma isStandardSmoothOfRelativeDimension_le {U V : X.Opens} {n m : ℕ}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) [Nonempty V]
    (hn : (f.appLE ⊤ U (by simp)).hom.IsStandardSmoothOfRelativeDimension n)
    (hm : (f.appLE ⊤ V (by simp)).hom.IsStandardSmoothOfRelativeDimension m)
    {x : X} (hxU : x ∈ U) (hxV : x ∈ V) : n ≤ m := by
  obtain ⟨g, hgV, hxg⟩ := hU.exists_basicOpen_le (V := V) ⟨x, hxV⟩ hxU
  have hne : Nonempty (X.basicOpen g) := ⟨⟨x, hxg⟩⟩
  have hZ : Order.krullDim (X.basicOpen g) = n :=
    orderKrullDim_eq_of_isStandardSmoothOfRelativeDimension f (hU.basicOpen g)
      (isStandardSmoothOfRelativeDimension_appLE_basicOpen f hU g hn)
  have hVdim : Order.krullDim V = m :=
    orderKrullDim_eq_of_isStandardSmoothOfRelativeDimension f hV hm
  have := orderKrullDim_mono (X := X) hgV
  rw [hZ, hVdim] at this
  exact_mod_cast this

/-- 在整概形上，标准光滑仿射坐标图的相对维数与所选的
坐标图无关。 -/
lemma isStandardSmoothOfRelativeDimension_eq [IsIntegral X] {U V : X.Opens} {n m : ℕ}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) [Nonempty U] [Nonempty V]
    (hn : (f.appLE ⊤ U (by simp)).hom.IsStandardSmoothOfRelativeDimension n)
    (hm : (f.appLE ⊤ V (by simp)).hom.IsStandardSmoothOfRelativeDimension m) : n = m := by
  obtain ⟨x⟩ := ‹Nonempty U›
  obtain ⟨y⟩ := ‹Nonempty V›
  obtain ⟨z, hzU, hzV⟩ : ((U : Set X) ∩ (V : Set X)).Nonempty := by
    obtain ⟨z, -, hz⟩ := (IrreducibleSpace.isIrreducible_univ X).2 (U : Set X) (V : Set X) U.2 V.2
      ⟨x.1, trivial, x.2⟩ ⟨y.1, trivial, y.2⟩
    exact ⟨z, hz⟩
  exact le_antisymm (isStandardSmoothOfRelativeDimension_le f hU hV hn hm hzU hzV)
    (isStandardSmoothOfRelativeDimension_le f hV hU hm hn hzV hzU)

/-- 光滑整复概形在各处具有同一光滑相对维数。 -/
lemma exists_smoothOfRelativeDimension [IsIntegral X] [Smooth f] :
    ∃ n : ℕ, SmoothOfRelativeDimension n f := by
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  obtain ⟨V₀, hV₀, hx₀, hs₀⟩ := _root_.OAI.AlgebraicGeometry.ComplexPoint.SmoothCoordinates.Smooth.exists_affine_isStandardSmooth f x₀
  have hne₀ : Nonempty V₀ := ⟨⟨x₀, hx₀⟩⟩
  obtain ⟨n, hn⟩ := _root_.OAI.AlgebraicGeometry.Smooth.Equidimensional.RingHom.IsStandardSmooth.exists_isStandardSmoothOfRelativeDimension hs₀
  refine ⟨n, ⟨fun x ↦ ?_⟩⟩
  obtain ⟨V, hV, hxV, hs⟩ := _root_.OAI.AlgebraicGeometry.ComplexPoint.SmoothCoordinates.Smooth.exists_affine_isStandardSmooth f x
  have hne : Nonempty V := ⟨⟨x, hxV⟩⟩
  obtain ⟨m, hm⟩ := _root_.OAI.AlgebraicGeometry.Smooth.Equidimensional.RingHom.IsStandardSmooth.exists_isStandardSmoothOfRelativeDimension hs
  refine ⟨⊤, isAffineOpen_top _, V, hV, hxV, by simp, ?_⟩
  rwa [isStandardSmoothOfRelativeDimension_eq f hV₀ hV hn hm]

/-- 光滑整复概形的相对维数唯一。若该概形是相对维数为 `d` 的光滑概形，
则这个维数必为 `dim X`。这是
`SmoothOfRelativeDimension.of_isIntegral` 的逆向命题，借此可将已绑定的相对维数参数
替换为典范维数。 -/
theorem SmoothOfRelativeDimension.dim_eq [IsIntegral X] [Smooth f] (d : ℕ)
    [SmoothOfRelativeDimension d f] : _root_.OAI.Topology.Dimension.Basic.TopologicalSpace.dim X = d := by
  rw [_root_.OAI.Topology.Dimension.BasicEq.TopologicalSpace.dim_eq_krullDim,
    _root_.OAI.AlgebraicGeometry.Smooth.PointwiseDimension.SmoothOfRelativeDimension.orderKrullDim_eq_complex (f := f) (d := d)]
  simp

/-- 光滑整复概形是相对维数为 `dim X` 的光滑概形。

因此，光滑整复概形的相对维数是一项冗余数据，
从概形本身即可将其恢复为 `dim X`。 -/
instance SmoothOfRelativeDimension.of_isIntegral [IsIntegral X] [Smooth f] :
    SmoothOfRelativeDimension (_root_.OAI.Topology.Dimension.Basic.TopologicalSpace.dim X) f := by
  obtain ⟨n, hn⟩ := _root_.OAI.AlgebraicGeometry.Smooth.Equidimensional.exists_smoothOfRelativeDimension f
  have hdim : _root_.OAI.Topology.Dimension.Basic.TopologicalSpace.dim X = n := by
    rw [_root_.OAI.Topology.Dimension.BasicEq.TopologicalSpace.dim_eq_krullDim,
      _root_.OAI.AlgebraicGeometry.Smooth.PointwiseDimension.SmoothOfRelativeDimension.orderKrullDim_eq_complex (f := f) (d := n)]
    simp
  rwa [hdim]

end

end

end OAI.AlgebraicGeometry.Smooth.Equidimensional
