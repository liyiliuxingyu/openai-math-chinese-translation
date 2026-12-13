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
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.LocalGenerator

import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.ClosedPointDimension
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import HodgeConjecture.Lemmas.AlgebraicTopology.LocalHomology.ChartFundamentalClassGenerator
import HodgeConjecture.Lemmas.AlgebraicTopology.LocalHomology.FundamentalClassGenerator
import HodgeConjecture.Lemmas.AlgebraicTopology.LocalHomology.PuncturedEuclidean

namespace OAI.AlgebraicGeometry.Cycle.LocalPurity

/-!
# 循环分支上的局部对偶类

由循环分支的光滑点集上的精确坐标得到的局部基本类
非零。由于它生成局部同调，恰有一个局部上同调类
在它上的取值为一，而这个归一化对偶类生成以
选定点为支撑的上同调。

这是分支的光滑邻域上的内蕴纯性，尚不足以得到余维为
`p` 时的环境纯性。后者需要用 Thom 或 Gysin 同构比较
`2 * (d - p)` 次内蕴局部同调与环境空间中以该分支为支撑的
`2 * p` 次上同调。
-/

noncomputable section

open _root_.CategoryTheory _root_.Topology

namespace AlgebraicTopology
open _root_.AlgebraicTopology
namespace Singular
open _root_.AlgebraicTopology
open _root_.OAI.AlgebraicTopology.Singular

variable {R M : Type*} [Field R] [AddCommGroup M] [Module R M]

/-- 设 `M` 为域 `R` 上的向量空间，`z ∈ M` 为非零向量。这里选取一个线性
泛函 `M → R`，使得 `z` 映到 `1`。当维数大于一时，
该条件未必能唯一确定这个泛函。 -/
def normalizedDual (z : M) (hz : z ≠ 0) : Module.Dual R M :=
  Classical.choose (Module.Projective.exists_dual_eq_one R hz)

/-- 设 `R` 为域，`(X, A)` 为拓扑空间对，`z` 为相对奇异
同调 `H_n(X, A; R)` 中的非零类。在这个同调群上选择一个将 `z` 映到 `1` 的线性泛函，
再利用泛系数定理给出的同构得到 `H^n(X, A; R)` 中的类。这里给出所得的
上同调类。当同调为一维时，仅凭归一化条件就能唯一确定该类。 -/
def normalizedRelativeCoclass {R : Type*} [Field R] {X : TopPair} {n : ℕ}
    (z : _root_.OAI.AlgebraicTopology.Singular.Cohomology.RelativeHomology R X n) (hz : z ≠ 0) : _root_.OAI.AlgebraicTopology.Singular.Cohomology.RelativeCohomology R X n :=
  (_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeCohomologyEquivDualHomology R X n).symm (normalizedDual z hz)

end Singular
end AlgebraicTopology

end

end OAI.AlgebraicGeometry.Cycle.LocalPurity
