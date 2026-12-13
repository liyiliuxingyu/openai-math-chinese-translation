/-
Copyright 2026 Paul Lezeau and The Formal Conjectures Authors.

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
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Excision.CoverSmallQuasiIso

import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Subdivision.AffineRelativeMesh
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Subdivision.AffineSupport

namespace OAI.AlgebraicTopology.Singular.ExcisionOpenCover

/-!
本模块移植自 Paul Lezeau 在以下拉取请求中提供的相应文件，
即 `sphere-six-complex` 的拉取请求 #49，遵循 Apache-2.0 许可证。

# 开覆盖的小链逼近

本文件综合运用仿射网格尺度的几何定理、对各代置换的精确展开、
自适应的拟同构论证以及投射性。由此得到适用于每个开覆盖的
经典小奇异链定理，无需附加假设。
-/

section

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits Set

section
section

variable {ι : Type} (X : TopCat) (U : ι → Set X)

/-- 经典小链逼近定理断言，对整系数奇异链，从属于开覆盖的链的包含映射
是链同伦等价。 -/
theorem coverSmallChainApproximation_of_openCover
    (hUopen : ∀ i, IsOpen (U i)) (hUcover : ⋃ i, U i = Set.univ) :
    HomologicalComplex.homotopyEquivalences AddCommGrpCat (ComplexShape.down ℕ)
      (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallIntegralSingularChainInclusion X U) :=
  _root_.OAI.AlgebraicTopology.Singular.CoverSmallQuasiIso.coverSmallChainApproximation_of_eventuallySmall X U
    (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffineSupport.coverSmallAffineSubdivisionEventuallySmall_of_openCover X U hUopen hUcover)

/-- 为小链逼近选定的链同伦等价。 -/
noncomputable def coverSmallChainHomotopyEquiv_of_openCover
    (hUopen : ∀ i, IsOpen (U i)) (hUcover : ⋃ i, U i = Set.univ) :
    HomotopyEquiv (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.CoverSmallIntegralSingularChainComplex X U)
      (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.IntegralSingularChainComplexObj X) :=
  (coverSmallChainApproximation_of_openCover X U hUopen hUcover).choose

theorem coverSmallChainHomotopyEquiv_of_openCover_hom
    (hUopen : ∀ i, IsOpen (U i)) (hUcover : ⋃ i, U i = Set.univ) :
    (coverSmallChainHomotopyEquiv_of_openCover X U hUopen hUcover).hom =
      _root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallIntegralSingularChainInclusion X U :=
  (coverSmallChainApproximation_of_openCover X U hUopen hUcover).choose_spec

end
end

end
end

end OAI.AlgebraicTopology.Singular.ExcisionOpenCover
