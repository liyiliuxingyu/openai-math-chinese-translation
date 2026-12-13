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
import OAI.Algebra.Ring.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 从域到复数域 -/

namespace OAI.Algebra.Foundations.FieldToComplex

noncomputable section

/-!
# 复数域中的系数域

猜想的陈述仅通过证明间接引用本文件中的定义及相关引理，
因此陈述本身不会检查它们。由证明无关性可知，
无论它们如何构造，都不会改变猜想所断言的内容。
-/

section

variable (K : Type) [Field K] [Algebra K ℂ]

/-- 包含映射 `K → ℂ` 的一个有理线性收缩映射。它的存在性源于
域上向量空间之间的单射线性映射都是分裂的。 -/
noncomputable def complexToFieldLinear : ℂ →ₗ[K] K :=
  Classical.choose <| (Algebra.linearMap K ℂ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap K ℂ).injective)

end

variable (K : Type) [Field K] [Algebra K ℂ]

/-- 选定的有理线性收缩映射是 `K → ℂ` 的左逆。 -/
lemma complexToFieldLinear_comp_algebraMap :
    complexToFieldLinear K ∘ₗ Algebra.linearMap K ℂ = LinearMap.id :=
  Classical.choose_spec <| (Algebra.linearMap K ℂ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap K ℂ).injective)

@[simp] lemma complexToFieldLinear_algebraMap (q : K) :
    complexToFieldLinear K (algebraMap K ℂ q) = q :=
  LinearMap.congr_fun (complexToFieldLinear_comp_algebraMap K) q

end

end OAI.Algebra.Foundations.FieldToComplex
