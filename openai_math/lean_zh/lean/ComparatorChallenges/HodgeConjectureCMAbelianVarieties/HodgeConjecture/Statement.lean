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
import HodgeConjecture.Definitions.AlgebraicGeometry.Cycle.FundamentalClass
import HodgeConjecture.Lemmas.AlgebraicGeometry.Hodge.Filtration

namespace OAI.AlgebraicGeometry.Foundations.Core

open scoped OAI.AlgebraicGeometry.Hodge.Filtration.ComplexPoint

/-!
# Hodge 猜想

本文件只陈述 Hodge 猜想，未给出证明。

Hodge 猜想断言，对任意非奇异复射影簇 `X` 及自然数
`p`，`X` 上每个 `2p` 次有理 Hodge 类，都是
 `X` 中余维为 `p` 的代数子簇的类的有理线性组合。

## 参考文献

[P. Deligne, *The Hodge Conjecture*](https://www.claymath.org/wp-content/uploads/2022/02/MPPc.pdf)
-/

open _root_.CategoryTheory _root_.AlgebraicGeometry OAI.AlgebraicGeometry.ComplexPoint

/-- **Hodge 猜想**的陈述。

对任意非奇异复射影簇 `X` 和自然数 `p`，`X` 上每个 `2p` 次有理 Hodge 类，
都是 `X` 中余维为 `p` 的代数子簇的类的有理线性组合。
这里的代数子空间为 `algebraicCycleClassSpan`，即由
`Cycle.FundamentalClass` 中以余维为 `p` 的点为指标的各分量的类张成的子空间。 -/
def _root_.OAI.AlgebraicGeometry.Foundations.Core : Prop :=
  ∀ (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [_root_.OAI.AlgebraicGeometry.Foundations.ProjectiveSpaceIs.IsProjective X.hom] (p : ℕ),
    Hdg^p(X; ℚ) ≤ _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.algebraicCycleClassSpan X p

end OAI.AlgebraicGeometry.Foundations.Core
