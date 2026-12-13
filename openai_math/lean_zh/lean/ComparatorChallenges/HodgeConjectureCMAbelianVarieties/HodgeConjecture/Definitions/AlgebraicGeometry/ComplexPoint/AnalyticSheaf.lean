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
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import Mathlib.Geometry.Manifold.Sheaf.Basic

namespace OAI.AlgebraicGeometry.ComplexPoint.AnalyticSheaf

open _root_.AlgebraicGeometry

/-!
# 复点上的全纯函数

对相对维数为 `d` 的光滑复概形，利用
`ComplexPoint.SmoothCoordinates` 中构造的代数平展坐标图，可在其复点集上赋予典范的坐标空间结构。
本文件定义其全纯函数层。该层的截面是在这些坐标图下
复解析的复值函数。Mathlib 用流形上
`ω` 阶可微来表示复解析性。

该层及其环运算均由局部谓词构造层的方法给出。
-/

noncomputable section

open _root_.CategoryTheory _root_.TopologicalSpace _root_.Topology
open scoped ContDiff _root_.Manifold

section
section

open _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point

variable (X : Over (Spec ↧ℂ)) (d : ℕ)

/-- 设 `X` 为 `ℂ` 上相对维数为 `d` 的光滑概形。在其解析空间 `X(ℂ)` 上，
这个层将开集 `U` 对应到 `U` 上在所选平展坐标图下解析的
复值函数所成的集合。限制映射就是函数的限制，
此处该层取值于集合范畴。 -/
def _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.holomorphicFunctionSheafToTypes [SmoothOfRelativeDimension d X.hom] :
    TopCat.Sheaf (Type) (TopCat.of (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X)) :=
  (contDiffWithinAt_localInvariantProp (I := 𝓘(ℂ, Fin d → ℂ))
    (I' := 𝓘(ℂ)) ω).sheaf (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X) ℂ

instance _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.holomorphicFunctionSheafToTypes.commRing [SmoothOfRelativeDimension d X.hom]
    (U : (Opens (TopCat.of (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X)))ᵒᵖ) :
    CommRing ((_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.holomorphicFunctionSheafToTypes X d).presheaf.obj U) :=
  inferInstanceAs <| CommRing
    C^ω⟮𝓘(ℂ, Fin d → ℂ), (Opposite.unop U : Opens (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X)); ℂ⟯

/-- 设 `X` 为 `ℂ` 上相对维数为 `d` 的光滑概形。这个交换环预层
定义在解析空间 `X(ℂ)` 上，将每个开集 `U` 对应到全纯函数 `U
→ ℂ` 所成的环，环运算逐点定义，限制映射由函数的限制给出。 -/
def _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.holomorphicFunctionPresheaf [SmoothOfRelativeDimension d X.hom] :
    TopCat.Presheaf CommRingCat (TopCat.of (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X)) where
  obj U := CommRingCat.of
    ((_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.holomorphicFunctionSheafToTypes X d).presheaf.obj U)
  map h := CommRingCat.ofHom <|
    ContMDiffMap.restrictRingHom 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ℂ <|
      CategoryTheory.leOfHom h.unop
  map_id _ := rfl
  map_comp _ _ := rfl

/-- 设 `X` 为 `ℂ` 上相对维数为 `d` 的光滑概形。这里给出交换环层
`𝒪`，它定义在 `X(ℂ)` 上，在解析开集 `U` 上的截面为函数 `U → ℂ`，
它们在所选平展坐标图下解析，环运算逐点定义。 -/
def _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.holomorphicFunctionSheaf [SmoothOfRelativeDimension d X.hom] :
    TopCat.Sheaf CommRingCat (TopCat.of (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X)) where
  obj := _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.holomorphicFunctionPresheaf X d
  property := by
    rw [CategoryTheory.Presheaf.isSheaf_iff_isSheaf_forget _ _
      (CategoryTheory.forget CommRingCat)]
    exact (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.holomorphicFunctionSheafToTypes X d).property

end
end

end

end OAI.AlgebraicGeometry.ComplexPoint.AnalyticSheaf
