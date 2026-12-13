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
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Basic
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Sheaf.SubdivisionCochain
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff

namespace OAI.AlgebraicGeometry.ComplexPoint.ProjectiveParacompact

open _root_.AlgebraicGeometry

/-!
# 光滑射影概形解析化后的仿紧开子集

光滑复射影代数簇的解析化是紧 Hausdorff 空间，且具有以有限维
复向量空间为模型的代数坐标图。因此，它的每个开子集
都是仿紧的。这就提供了由奇异上链给出的松层分解
所需的遗传仿紧性条件。
-/

noncomputable section

open _root_.TopologicalSpace
open _root_.CategoryTheory

section
section

open _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point

variable (X : Over (Spec ↧ℂ))
  [_root_.OAI.AlgebraicGeometry.Foundations.ProjectiveSpaceIs.IsProjective X.hom]

/-- 光滑复射影概形的解析化空间的每个开子集都是仿紧的。 -/
theorem _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.openParacompactSpace [IsIntegral X.left] [Smooth X.hom]
    (U : Opens (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X)) : ParacompactSpace U :=
  _root_.OAI.Topology.Foundations.ChartedSpaceParacompact.TopologicalSpace.opens_paracompactSpace_of_compact_chartedSpace (H := Fin (_root_.OAI.Topology.Dimension.Basic.TopologicalSpace.dim X.left) → ℂ) U

end
end

end

end OAI.AlgebraicGeometry.ComplexPoint.ProjectiveParacompact
