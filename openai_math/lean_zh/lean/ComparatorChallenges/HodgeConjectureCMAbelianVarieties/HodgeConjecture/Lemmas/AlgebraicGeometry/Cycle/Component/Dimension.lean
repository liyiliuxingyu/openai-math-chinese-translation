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

namespace OAI.AlgebraicGeometry.Cycle.ComponentDimension

open _root_.AlgebraicGeometry

/-!
# 约化循环分支的维数

本文件把概形点的约化闭包的序理论维数与环境概形中的
特殊化序联系起来。借助这些结果，可以把计算分支维数时
纯拓扑的部分与光滑代数簇情形所需的链状性维数公式
分开处理。

Mathlib 目前尚无关于链状概形或等维概形的接口，其
`SmoothOfRelativeDimension` 接口也没有将相对维数与 `Order.height` 或
`Order.coheight` 联系起来。因此本文件无条件地证明了恒等式
`dim(closure {x}) = height(x)`，但未进一步断言光滑代数簇的维数公式
`height(x) + coheight(x) = dim(X)`。
-/

noncomputable section

open _root_.CategoryTheory _root_.Topology _root_.TopologicalSpace

section

/-- 一个点属于约化循环分支，等价于它属于定义该分支的闭包。 -/
lemma mem_cycleComponent_support_iff (X : Scheme) (x y : X) :
    y ∈ (Scheme.IdealSheafData.vanishingIdeal
        (X := X) ⟨closure {x}, isClosed_closure⟩).support ↔
      y ∈ closure {x} := by aesop

/-- `x` 的约化闭包中的点恰为特殊化序中位于 `x` 下方的特殊化点。

这是关于特殊化预序的序同构，也是计算循环分支维数时
序理论部分的核心。 -/
def cycleComponentOrderIsoIic (X : Scheme) (x : X) :
    _root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponent X x ≃o Set.Iic x :=
  let e : _root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponent X x ≃ Set.Iic x :=
    { toFun := fun y ↦ ⟨_root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponentι X x y, show _root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponentι X x y ≤ x by
        rw [Scheme.le_iff_specializes, specializes_iff_mem_closure]
        exact (mem_cycleComponent_support_iff X x (_root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponentι X x y)).mp y.2⟩
      invFun := fun y ↦ ⟨y.1, by
        apply (mem_cycleComponent_support_iff X x y.1).mpr
        rw [← specializes_iff_mem_closure, ← Scheme.le_iff_specializes]
        exact y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  ⟨e, by
    intro a b
    change (_root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponentι X x a ≤ _root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponentι X x b) ↔ a ≤ b
    rw [Scheme.le_iff_specializes, Scheme.le_iff_specializes]
    exact (_root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponentι X x).isClosedEmbedding.isInducing.specializes_iff⟩

@[simp]
lemma cycleComponentOrderIsoIic_apply (X : Scheme) (x : X) (y : _root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponent X x) :
    (cycleComponentOrderIsoIic X x y : X) = _root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponentι X x y :=
  rfl

@[simp]
lemma cycleComponentOrderIsoIic_symm_apply_coe
    (X : Scheme) (x : X) (y : Set.Iic x) :
    _root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponentι X x ((cycleComponentOrderIsoIic X x).symm y) = y :=
  rfl

/-- 概形的拓扑 Krull 维数等于其特殊化预序的
Krull 维数。 -/
lemma Scheme.topologicalKrullDim_eq_orderKrullDim (X : Scheme) :
    topologicalKrullDim X = Order.krullDim X :=
  Order.krullDim_eq_of_orderIso
    (irreducibleSetEquivPoints (α := X))

/-- `x` 的约化闭包的序理论 Krull 维数恰好等于
`x` 在环境概形中的高度。 -/
lemma orderKrullDim_cycleComponent (X : Scheme) (x : X) :
    Order.krullDim (_root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponent X x) = Order.height x := by
  rw [Order.krullDim_eq_of_orderIso (cycleComponentOrderIsoIic X x)]
  exact (Order.height_eq_krullDim_Iic x).symm

/-- `x` 的约化闭包的拓扑 Krull 维数恰好等于
`x` 在环境概形中的序理论高度。 -/
lemma topologicalKrullDim_cycleComponent (X : Scheme) (x : X) :
    topologicalKrullDim (_root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponent X x) = Order.height x := by
  rw [_root_.OAI.AlgebraicGeometry.Cycle.ComponentDimension.Scheme.topologicalKrullDim_eq_orderKrullDim]
  exact orderKrullDim_cycleComponent X x

end

end

end OAI.AlgebraicGeometry.Cycle.ComponentDimension
