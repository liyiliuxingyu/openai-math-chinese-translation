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
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.Topology.Sheaves.Abelian

namespace OAI.AlgebraicTopology.Sheaf.Constant

open _root_.TopCat
open _root_.TopCat.Presheaf
open _root_.TopCat.Sheaf

/-!
# 拓扑空间上的常值加法群预层与常值加法群层

`CategoryTheory.constantSheaf` 对景上的常值预层作层化。本文件
将常值预层及其层化特化到拓扑空间的开集所构成的景上，
取值于加法群范畴。二者各有两套记号，取决于给出取值的方式。
若给定对象 `A : AddCommGrpCat`，则记为 `𝓒ᵖ[X; A]` 和 `𝓒[X; A]`。若给定类型 `R`，
且其带有 `AddCommGroup` 实例（如域、环、`ℤ`），则记为 `𝓒ᵖ(X; R)` 和 `𝓒(X; R)`。
-/

noncomputable section

open _root_.CategoryTheory _root_.TopologicalSpace

universe u

namespace TopCat
open _root_.TopCat
namespace Presheaf
open _root_.TopCat
open _root_.TopCat.Presheaf

variable (X : TopCat.{u})

/-- 设 `X` 为拓扑空间，`A` 为阿贝尔群。常值预层将 `X` 的每个开子集
（包括空集）映到 `A`，将每个包含映射映到
恒等同态。 -/
abbrev const (A : AddCommGrpCat.{u}) : TopCat.Presheaf AddCommGrpCat.{u} X :=
  (Functor.const (Opens X)ᵒᵖ).obj A

@[inherit_doc _root_.OAI.AlgebraicTopology.Sheaf.Constant.TopCat.Presheaf.const]
notation3 "𝓒ᵖ[" X "; " A "]" => _root_.OAI.AlgebraicTopology.Sheaf.Constant.TopCat.Presheaf.const X A

/-- `X` 上取值为 `R` 的加法群的常值预层。 -/
notation3 "𝓒ᵖ(" X "; " R ")" => _root_.OAI.AlgebraicTopology.Sheaf.Constant.TopCat.Presheaf.const X (AddCommGrpCat.of R)

end Presheaf
end TopCat

section
namespace TopCat
open _root_.TopCat

variable (X : TopCat.{u})

/-- 设 `X` 为拓扑空间。该函子将阿贝尔群 `A` 映到由 `X` 的开子集到 `A` 的
局部常值函数所成的层，此层由常值预层层化得到。
群同态通过与这些函数后复合而作用。 -/
abbrev constantFunctor :
    AddCommGrpCat.{u} ⥤ CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  CategoryTheory.constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}

/-- 设 `X` 为拓扑空间，`A` 为阿贝尔群。常值层 `A_X` 将每个开集
`U` 映到局部常值函数 `U → A` 所成的群，采用逐点加法和
函数的限制映射。它由常值预层层化定义。 -/
abbrev const (A : AddCommGrpCat.{u}) : TopCat.Sheaf AddCommGrpCat.{u} X :=
  (constantFunctor X).obj A

@[inherit_doc _root_.OAI.AlgebraicTopology.Sheaf.Constant.TopCat.const]
notation3 "𝓒[" X "; " A "]" => _root_.OAI.AlgebraicTopology.Sheaf.Constant.TopCat.const X A

/-- `X` 上取值为 `R` 的加法群的常值层。 -/
notation3 "𝓒(" X "; " R ")" => _root_.OAI.AlgebraicTopology.Sheaf.Constant.TopCat.const X (AddCommGrpCat.of R)

end TopCat
end

end

end OAI.AlgebraicTopology.Sheaf.Constant
