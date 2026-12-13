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
import Mathlib.AlgebraicGeometry.Scheme

import HodgeConjecture.Mathlib.CategoryTheory.ConcreteCategory.Notation

namespace OAI.AlgebraicGeometry.Over.Basic

open _root_.AlgebraicGeometry

/-!
# 截面环上的代数结构

在固定环上讨论概形时，概形的截面环具有自然的代数结构，
而 Mathlib 目前尚未提供这个结构。这里将它定义为标有 `instance_reducible` 的定义，
不将其注册为实例，以免与
 `Mathlib.AlgebraicGeometry.Group.Affine` 中的实例形成菱形依赖。
-/

section

open _root_.CategoryTheory

section

/-- 仿射簇上概形的截面环所具有的代数结构。 -/
@[instance_reducible]
noncomputable def overSpecAlgebra {R : Type*} [CommRing R] (X : Over (Spec ↧R)) (U : X.left.Opens) :
    Algebra R Γ(X.left, U) :=
  (X.hom.appLE ⊤ U (by simp)).hom.comp (Scheme.ΓSpecIso ↧R).inv.hom |>.toAlgebra

end

end

end OAI.AlgebraicGeometry.Over.Basic
