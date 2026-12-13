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
import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.AnalyticSheaf

namespace OAI.AlgebraicGeometry.ComplexPoint.AnalyticSheafOn

open _root_.AlgebraicGeometry

/-!
# 复点上的全纯函数

下列引理讨论的定义见模块
`HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.AnalyticSheaf`。
-/

noncomputable section

open _root_.CategoryTheory _root_.TopologicalSpace _root_.Topology
open scoped ContDiff _root_.Manifold

section
section

open _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point

variable (X : Over (Spec ↧ℂ)) (d : ℕ)

/-- 在复点空间的坐标图结构下，全纯函数层的截面是取值于 `ℂ` 的
解析映射。 -/
lemma _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.holomorphicFunctionSheaf_section_analytic [SmoothOfRelativeDimension d X.hom]
    {U : (Opens (TopCat.of (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X)))ᵒᵖ}
    (s : (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.holomorphicFunctionSheaf X d).presheaf.obj U) :
    ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ω s.1 :=
  (contDiffWithinAt_localInvariantProp ω).section_spec _ _ _ _

end
end

end

end OAI.AlgebraicGeometry.ComplexPoint.AnalyticSheafOn
