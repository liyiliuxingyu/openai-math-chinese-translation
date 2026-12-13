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
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Sheaf.SubdivisionCochain
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.Order

namespace OAI.AlgebraicTopology.Singular.RelativeCochainCone

/-!
# 用上链映射锥描述相对奇异上同调

对拓扑空间对 `A ⊆ X`，奇异上链的限制映射是
包含映射 `C_*(A) ⟶ C_*(X)` 的代数对偶。本文件在不假设有限维的
条件下证明，该限制映射的映射锥的 `n - 1` 次上同调是 `H^n(X, A)`，
即对相对链复形取对偶得到的上链复形的 `n` 次上同调。

证明中先对逐次短正合列
`C_*(A) ⟶ C_*(X) ⟶ C_*(X, A)` 取对偶，再将所得上链复形补零延拓到
所有整数次数，最后将相应三角的旋转与 Mathlib 的映射锥三角进行比较。
-/

noncomputable section

open _root_.CategoryTheory Limits
open _root_.CategoryTheory.Pretriangulated

universe u

section
section

variable (R : Type u) [CommRing R]

set_option backward.isDefEq.respectTransparency false in
/-- 设 `R` 为交换环，`(X, A)` 为拓扑空间对，其中 `A` 嵌入 `X`。这里给出
非负次上链复形的序列 `C^*(X, A; R) → C^*(X; R) → C^*(A; R)`。两个映射
分别是在 `A` 上为零的上链的包含映射和到 `A` 的限制映射，二者的复合为零。 -/
def relativeDualCochainShortComplexNat (X : TopPair.{u}) :
    ShortComplex (CochainComplex (ModuleCat.{u} R) ℕ) :=
  ShortComplex.mk
    (_root_.OAI.Algebra.Homology.LinearDual.HomologicalComplex.linearDualMap (_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainProjection R X))
    (_root_.OAI.Algebra.Homology.LinearDual.HomologicalComplex.linearDualMap ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.chainPairFunctor R).obj X).hom)
    (by
      ext n φ
      change Module.Dual R (((_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainFunctor R).obj X).X n) at φ
      apply LinearMap.ext
      intro x
      change φ (((((_root_.OAI.AlgebraicTopology.Singular.Cohomology.chainPairFunctor R).obj X).hom ≫
        _root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainProjection R X).f n).hom x) = 0
      rw [_root_.OAI.AlgebraicTopology.Singular.CohomologyTo.subspaceChainMap_relativeChainProjection]
      exact map_zero φ)

/-- 设 `R` 为交换环，`(X, A)` 为拓扑空间对，其中 `A` 嵌入 `X`。这里给出
序列 `C^*(X, A; R) → C^*(X; R) → C^*(A; R)`，其中各复形均通过补零延拓到
负整数次数。两个映射分别是在 `A` 上为零的上链的包含映射和到
`A` 的限制映射。 -/
def relativeDualCochainShortComplexInt (X : TopPair.{u}) :
    ShortComplex (CochainComplex (ModuleCat.{u} R) ℤ) :=
  (relativeDualCochainShortComplexNat R X).map
    (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{u} R))

/-- 设 `R` 为交换环，`(X, A)` 为拓扑空间对，其中 `A` 嵌入 `X`。这个
映射 `C^*(X; R) → C^*(A; R)` 沿 `A` 的嵌入限制奇异上链。两个
复形均以整数为指标，且在负次均为零。 -/
def relativeCochainRestrictionInt (X : TopPair.{u}) :
    ((_root_.OAI.Algebra.Homology.LinearDual.HomologicalComplex.linearDualCochainComplex (_root_.OAI.AlgebraicTopology.Singular.Cohomology.SingularChainComplex R X.fst)).extend
        ComplexShape.embeddingUpNat) ⟶
      ((_root_.OAI.Algebra.Homology.LinearDual.HomologicalComplex.linearDualCochainComplex ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.chainPairFunctor R).obj X).left).extend
        ComplexShape.embeddingUpNat) :=
  HomologicalComplex.extendMap
    (_root_.OAI.Algebra.Homology.LinearDual.HomologicalComplex.linearDualMap ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.chainPairFunctor R).obj X).hom)
    ComplexShape.embeddingUpNat

end
end

end

end OAI.AlgebraicTopology.Singular.RelativeCochainCone
