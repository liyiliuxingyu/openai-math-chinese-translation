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
import Mathlib.Algebra.Ring.Basic

namespace OAI.Algebra.Ring.Basic

open _root_.AddMonoidHom

/-!
# 作为加性自同态的左乘法

Mathlib 提供了 `AddMonoidHom.mulLeft` 及其化简引理 `coe_mulLeft`，并把映射
 `a ↦ AddMonoidHom.mulLeft a` 封装为 `AddMonoidHom.mul`，但尚未给出 `mulLeft`
与其参数的环结构之间的关系。下面四个引理补充了这些关系，
使得标量乘法可以作为加性自同态来处理。
-/

section

namespace AddMonoidHom
open _root_.AddMonoidHom

@[simp] lemma mulLeft_zero {R : Type*} [NonUnitalNonAssocSemiring R] :
    mulLeft (0 : R) = 0 := by
  ext
  simp

@[simp] lemma mulLeft_one {R : Type*} [NonAssocSemiring R] :
    mulLeft (1 : R) = AddMonoidHom.id R := by
  ext
  simp

@[simp] lemma mulLeft_add {R : Type*} [NonUnitalNonAssocSemiring R] (a b : R) :
    mulLeft (a + b) = mulLeft a + mulLeft b := by
  ext
  simp [add_mul]

@[simp] lemma mulLeft_mul {R : Type*} [NonUnitalSemiring R] (a b : R) :
    mulLeft (a * b) = (mulLeft a).comp (mulLeft b) := by
  ext
  simp [mul_assoc]

end AddMonoidHom

end

end OAI.Algebra.Ring.Basic
