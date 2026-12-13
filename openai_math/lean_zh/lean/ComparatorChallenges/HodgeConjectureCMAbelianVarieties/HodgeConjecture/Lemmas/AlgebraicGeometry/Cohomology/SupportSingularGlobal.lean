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
import HodgeConjecture.Lemmas.Algebra.Homology.MapExtendNaturality
import HodgeConjecture.Definitions.AlgebraicGeometry.Cohomology.GlobalSections
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.GlobalRestriction
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.RelativeCochainCone

namespace OAI.AlgebraicGeometry.Cohomology.SupportSingularGlobal

/-!
# 整体奇异上链的限制与相对上同调

本文件将未经层化的整体奇异上链的限制映射与
拓扑空间对的奇异链包含映射的代数对偶相等同。
-/

noncomputable section

open _root_.CategoryTheory Limits _root_.TopologicalSpace

namespace AlgebraicTopology
open _root_.AlgebraicTopology
namespace Singular
open _root_.AlgebraicTopology
open _root_.OAI.AlgebraicTopology.Singular

universe u v

variable (R : Type) [CommRing R] (X : TopCat.{0})

/-- 将未经层化的整体奇异上链复形零延拓到整数次。 -/
def globalRawSingularCochainComplexInt : CochainComplex AddCommGrpCat ℤ :=
  (_root_.OAI.AlgebraicTopology.Singular.SheafSubdivisionCochain.globalRawSingularCochainComplex R X).extend ComplexShape.embeddingUpNat

/-- 将来自子集的未经层化的整体奇异上链直像零延拓到
整数次。 -/
def globalRawPushforwardSingularCochainComplexInt (A : Set X) :
    CochainComplex AddCommGrpCat ℤ :=
  (_root_.OAI.AlgebraicTopology.Singular.GlobalRestriction.globalRawPushforwardSingularCochainComplex R
    (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.topologicalSubsetInclusion X A)).extend ComplexShape.embeddingUpNat

/-- 将未经层化的整体限制映射零延拓到整数次。 -/
def globalRawSingularRestrictionInt (A : Set X) :
    globalRawSingularCochainComplexInt R X ⟶
      globalRawPushforwardSingularCochainComplexInt R X A :=
  HomologicalComplex.extendMap
    (_root_.OAI.AlgebraicTopology.Singular.GlobalRestriction.globalRawSingularRestriction R (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.topologicalSubsetInclusion X A))
      ComplexShape.embeddingUpNat

end Singular
end AlgebraicTopology

end

end OAI.AlgebraicGeometry.Cohomology.SupportSingularGlobal
