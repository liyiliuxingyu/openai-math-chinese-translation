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
import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic

import HodgeConjecture.Mathlib.CategoryTheory.ConcreteCategory.Notation
import HodgeConjecture.Mathlib.Topology.Algebra.IsOpenUnits

namespace OAI.AlgebraicGeometry.ComplexPoint.BasicNe

open _root_.AlgebraicGeometry

/-!
# 交换环上的点与解析化

下列引理讨论的定义见模块
`HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic`。
-/

/-! ### 仅用于证明的构造 -/

section

open _root_.CategoryTheory _root_.Topology
open scoped CommRingCat.HomTopology

section

variable (R : Type) [CommRing R]

/-- 射影复概形是 Noether 概形。 -/
theorem isNoetherian_of_isProjective (X : Over (Spec ↧ℂ))
    [_root_.OAI.AlgebraicGeometry.Foundations.ProjectiveSpaceIs.IsProjective X.hom] : IsNoetherian X.left where
  toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian X.hom
  toCompactSpace := QuasiCompact.compactSpace_of_compactSpace X.hom

namespace Point

variable {R}

section Field

variable {K : Type} [Field K] {X : Over (Spec ↧K)}

/-- 在域上，一个 `K`-点由一个概形点及其剩余域的一个嵌入组成。

这是对 `stalkData` 的细化。从局部环到域的茎同态经由
剩余域分解。 -/
noncomputable def _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.residueData (z : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point K X) :
    Σ x : X.left, X.left.residueField x ⟶ ↧K :=
  Scheme.SpecToEquivOfField K X.left z.left

end Field

end Point

end

end

section

open _root_.CategoryTheory _root_.Topology
open scoped CommRingCat.HomTopology

section

variable (R : Type) [CommRing R]

namespace Point

variable {R}

section IsLocalRing

variable [IsLocalRing R] {X : Over (Spec ↧R)}

section Topology

variable [TopologicalSpace R]

variable [ContinuousMul R] [IsOpenUnits R]

/-- 位于概形开集之上的 `R`-点构成解析开集。 -/
lemma _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.isOpen_overOpen (U : X.left.Opens) :
    IsOpen (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.overOpen U : Set (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point R X)) := by
  simpa using _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.isOpen_overOpen_inter_preimage U 0 Set.univ isOpen_univ

end Topology

end IsLocalRing

section Field

variable {K : Type} [Field K] {X : Over (Spec ↧K)}

/-- 在域上，一个 `K`-点属于某主开集，当且仅当定义该主开集的函数
在此点处非零。 -/
lemma _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.mem_overOpen_basicOpen_iff_evaluate_ne_zero {U : X.left.Opens} (s : Γ(X.left, U))
    (z : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point K X) (hz : z ∈ _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.overOpen U) :
    z ∈ _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.overOpen (X.left.basicOpen s) ↔ _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.evaluate U s z ≠ 0 := by
  rw [_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.mem_overOpen_basicOpen_iff_isUnit_evaluate s z hz, isUnit_iff_ne_zero]

/-- 在域上，仿射开集的一个主开子集上的正则函数可表示为
整个仿射开集上两个正则函数之商。 -/
lemma _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.exists_evaluate_basicOpen_eq_div {U : X.left.Opens} (hU : IsAffineOpen U) (f : Γ(X.left, U))
    (t : Γ(X.left, X.left.basicOpen f)) :
    ∃ (k : ℕ) (a : Γ(X.left, U)), ∀ z : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point K X,
      z ∈ _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.overOpen (X.left.basicOpen f) →
        _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.evaluate (X.left.basicOpen f) t z = _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.evaluate U a z / _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.evaluate U f z ^ k := by
  obtain ⟨k, a, h⟩ :=
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.exists_evaluate_basicOpen_eq_inverse_mul (X := X) hU f t
  exact ⟨k, a, fun z hz ↦ by rw [h z hz, Ring.inverse_eq_inv', div_eq_inv_mul]⟩

end Field

end Point

end

end

end OAI.AlgebraicGeometry.ComplexPoint.BasicNe
