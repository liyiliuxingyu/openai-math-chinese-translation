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
import HodgeConjecture.Statement
import Mathlib.CategoryTheory.Monoidal.Grp

namespace OAI.AlgebraicGeometry.Foundations.Variants

open scoped OAI.AlgebraicGeometry.Hodge.Filtration.ComplexPoint

/-!
# Hodge 猜想的若干特殊情形

本文件只陈述 Hodge 猜想的若干特殊情形，未给出证明。其中三种情形
已有定理，即 Lefschetz (1,1) 定理、维数不超过三的簇的情形，
以及维数不超过五的阿贝尔簇的情形。对任意阿贝尔簇的情形，
问题仍未解决。

## 参考文献

* [P. Deligne, *The Hodge Conjecture*](https://www.claymath.org/wp-content/uploads/2022/02/MPPc.pdf)
* [B. Moonen and Yu. Zarhin, *Hodge classes on abelian varieties of low
  dimension*](https://arxiv.org/abs/math/9901113)
* [E. Markman, *Cycles on abelian 2n-folds of Weil type from secant sheaves on abelian
  n-folds*](https://arxiv.org/abs/2502.03415)
-/

section

open _root_.CategoryTheory _root_.AlgebraicGeometry OAI.AlgebraicGeometry.ComplexPoint _root_.TopologicalSpace

/-- **Lefschetz (1,1) 定理**的陈述，即余维为一的 Hodge 猜想。

这一情形已获证明。 -/
def LefschetzOneOne : Prop :=
  ∀ (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [_root_.OAI.AlgebraicGeometry.Foundations.ProjectiveSpaceIs.IsProjective X.hom],
    Hdg^1(X; ℚ) ≤ _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.algebraicCycleClassSpan X 1

/-- **维数不超过 `n` 时的 Hodge 猜想**的陈述。

当 `n ≤ 3` 时，这一结论是定理，可由 Lefschetz (1,1) 定理和强
Lefschetz 定理推出。 -/
def HodgeConjectureInDimensionLE (n : ℕ) : Prop :=
  ∀ (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [_root_.OAI.AlgebraicGeometry.Foundations.ProjectiveSpaceIs.IsProjective X.hom],
    _root_.OAI.Topology.Dimension.Basic.TopologicalSpace.dim X.left ≤ n → ∀ p : ℕ, Hdg^p(X; ℚ) ≤ _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.algebraicCycleClassSpan X p

/-- **阿贝尔簇的 Hodge 猜想**的陈述。`ℂ` 上的阿贝尔簇是
 `Spec ℂ` 上的整光滑射影群对象。

这个问题仍未解决。 -/
def HodgeConjectureForAbelianVarieties : Prop :=
  ∀ (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [_root_.OAI.AlgebraicGeometry.Foundations.ProjectiveSpaceIs.IsProjective X.hom] [GrpObj X]
    (p : ℕ),
    Hdg^p(X; ℚ) ≤ _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.algebraicCycleClassSpan X p

/-- **维数不超过 `n` 的阿贝尔簇的 Hodge 猜想**的陈述。

当 `n ≤ 5` 时，这一结论是定理。Moonen 和 Zarhin 证明了维数不超过五的
阿贝尔簇的 Hodge 环由除子类和 Weil 类生成，Markman 则
证明了 Weil 型四维阿贝尔簇上的 Weil 类是代数的。 -/
def HodgeConjectureForAbelianVarietiesInDimensionLE (n : ℕ) : Prop :=
  ∀ (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [_root_.OAI.AlgebraicGeometry.Foundations.ProjectiveSpaceIs.IsProjective X.hom] [GrpObj X],
    _root_.OAI.Topology.Dimension.Basic.TopologicalSpace.dim X.left ≤ n → ∀ p : ℕ, Hdg^p(X; ℚ) ≤ _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.algebraicCycleClassSpan X p

end

end OAI.AlgebraicGeometry.Foundations.Variants
