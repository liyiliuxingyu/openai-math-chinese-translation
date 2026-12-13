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
import HodgeConjecture.Mathlib.Algebra.Homology.Notation

import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Topology.Sheaves.Flasque

namespace OAI.AlgebraicTopology.Sheaf.FlasqueBoundedBelow

open _root_.TopCat
open _root_.TopCat.Sheaf

/-!
# 下有界正合松层复形的整体截面

下有界正合松层上链复形在取整体截面后仍然正合。
证明是初等的。从下界出发，借助循环层所处的短正合列
作归纳，可知各循环层均为松层。于是取整体截面
保持上述每个序列的正合性。

这正是比较下有界松层解消与逐项内射替换时
所需的无环复形引理。
-/

noncomputable section

open _root_.CategoryTheory Limits Opposite _root_.TopologicalSpace

section
namespace TopCat
open _root_.TopCat
namespace IsFlasque
open _root_.TopCat
open _root_.TopCat.Sheaf.IsFlasque

universe u

variable {X : TopCat.{u}}

namespace BoundedBelowComplex
open _root_.TopCat
open _root_.TopCat.Sheaf.IsFlasque

variable (K : CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} X) ℤ)

/-- 设 `X` 为拓扑空间。整体截面函子将阿贝尔群层 `F` 映到
`F(X)`，将层态射映到它在全空间截面上诱导的映射。 -/
def globalSectionsFunctor (X : TopCat.{u}) :
    TopCat.Sheaf AddCommGrpCat.{u} X ⥤ AddCommGrpCat.{u} :=
  (sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj (op (⊤ : Opens X))

noncomputable instance globalSectionsFunctor_additive :
    (globalSectionsFunctor X).Additive := by
  constructor
  intro A B f g
  change (((evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj (op (⊤ : Opens X))).map
      ((TopCat.Sheaf.forget AddCommGrpCat.{u} X).map (f + g))) = _
  rw [Functor.map_add, Functor.map_add]
  rfl

noncomputable instance globalSectionsFunctor_preservesFiniteLimits :
    PreservesFiniteLimits (globalSectionsFunctor X) := by
  let : PreservesFiniteLimits
      ((evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj (op (⊤ : Opens X))) :=
    inferInstance
  exact comp_preservesFiniteLimits (TopCat.Sheaf.forget AddCommGrpCat.{u} X)
    ((evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj (op (⊤ : Opens X)))

/-- 设 `X` 为拓扑空间，`K` 为 `X` 上以整数为指标的
阿贝尔群层的上链复形。这个阿贝尔群复形在 `n` 次的项为 `K^n(X)`，
其微分由 `K` 的微分在全空间上取值得到。 -/
def globalSectionsComplex
    (K : CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} X) ℤ) :
    CochainComplex AddCommGrpCat.{u} ℤ :=
  ((globalSectionsFunctor X).mapHomologicalComplex ℤᵘᵖ).obj K

end BoundedBelowComplex

end IsFlasque
end TopCat
end

end

end OAI.AlgebraicTopology.Sheaf.FlasqueBoundedBelow
