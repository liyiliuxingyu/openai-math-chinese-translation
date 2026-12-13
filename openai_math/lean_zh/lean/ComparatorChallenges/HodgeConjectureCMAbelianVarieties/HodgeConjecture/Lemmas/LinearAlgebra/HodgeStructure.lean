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
import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.Complex.Module

namespace OAI.LinearAlgebra.Foundations.HodgeStructureOf

/-!
# 有理 Hodge 结构

从猜想的陈述到本文件中的定义及有关引理的依赖路径
都要经过证明，因而陈述本身不会检视它们。由证明无关性可知，
这些定义及引理的具体构造方式不会改变猜想的内容。
-/

noncomputable section

open scoped DirectSum TensorProduct

universe u

namespace HodgeStructure

/-- 从 `K`-向量空间到其复化的典范映射。 -/
def ofBase (K : Type) [Field K] [Algebra K ℂ] (V : Type u) [AddCommGroup V] [Module K V] :
    V →ₗ[K] ℂ ⊗[K] V :=
  TensorProduct.mk K ℂ V 1

variable (V : Type u) [AddCommGroup V] [Module ℚ V]

/-- 有理向量空间复化后的复共轭。它对标量因子取共轭，
并固定每个有理向量。 -/
def conjugate : ℂ ⊗[ℚ] V →ₗ[ℚ] ℂ ⊗[ℚ] V :=
  TensorProduct.map (Complex.conjAe.restrictScalars ℚ).toLinearMap LinearMap.id

/-- 任意维有理向量空间 `V` 上权为 `n` 的纯分解，
其双次数取自然数值。

各分量以有序对 `(p,q)` 为指标，构成内直和。仅当
`p + q = n` 时分量才可能非零，复共轭交换 `(p,q)` 分量与 `(q,p)` 分量。 -/
structure Pure (n : ℕ) where
  /-- `V_ℂ` 中的 Hodge 分量 `V^{p,q}`。 -/
  piece : ℕ → ℕ → Submodule ℂ (ℂ ⊗[ℚ] V)
  /-- 指定权以外的 Hodge 分量均为零。 -/
  piece_eq_bot_of_add_ne : ∀ p q, p + q ≠ n → piece p q = ⊥
  /-- 复化空间中的每个向量都可唯一地分解为有限多个 Hodge 分量中向量的和。 -/
  isInternal : DirectSum.IsInternal (fun pq : ℕ × ℕ ↦ piece pq.1 pq.2)
  /-- 复共轭交换双次数的两个分量。 -/
  conjugate_mem_iff : ∀ p q x, conjugate V x ∈ piece p q ↔ x ∈ piece q p

namespace Pure

variable {V : Type u} [AddCommGroup V] [Module ℚ V] {n : ℕ}

/-- 余维为 `p` 的有理 Hodge 类，即复化后属于
中间 Hodge 分量 `V^{p,p}` 的有理向量。 -/
def hodgeClasses (p : ℕ) (H : _root_.OAI.LinearAlgebra.Foundations.HodgeStructureOf.HodgeStructure.Pure V (2 * p)) : Submodule ℚ V :=
  Submodule.comap (_root_.OAI.LinearAlgebra.Foundations.HodgeStructureOf.HodgeStructure.ofBase ℚ V) ((H.piece p p).restrictScalars ℚ)

end Pure

end HodgeStructure

end

noncomputable section

open scoped DirectSum TensorProduct

universe u

namespace HodgeStructure

@[simp]
lemma ofBase_apply (K : Type) [Field K] [Algebra K ℂ] (V : Type u) [AddCommGroup V] [Module K V]
    (v : V) : ofBase K V v = 1 ⊗ₜ[K] v := rfl

variable (V : Type u) [AddCommGroup V] [Module ℚ V]

@[simp]
lemma conjugate_tmul (z : ℂ) (v : V) :
    conjugate V (z ⊗ₜ[ℚ] v) = Complex.conjAe z ⊗ₜ[ℚ] v := rfl

@[simp]
lemma conjugate_ofBase (v : V) : conjugate V (ofBase ℚ V v) = ofBase ℚ V v := by
  simp

@[simp]
lemma conjugate_conjugate (x : ℂ ⊗[ℚ] V) : conjugate V (conjugate V x) = x := by
  refine TensorProduct.inductionOn x ?_ ?_
  · intro z v
    simp
  · intro x y hx hy
    simp [hx, hy]

end HodgeStructure

end

end OAI.LinearAlgebra.Foundations.HodgeStructureOf
