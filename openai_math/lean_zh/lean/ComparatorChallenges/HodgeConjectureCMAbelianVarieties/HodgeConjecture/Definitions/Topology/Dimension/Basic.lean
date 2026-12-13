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
import Mathlib.Topology.KrullDimension

import HodgeConjecture.Mathlib.Topology.KrullDimension

namespace OAI.Topology.Dimension.Basic

open _root_.TopologicalSpace

/-!
# 不可约拓扑空间的维数
-/

noncomputable section

namespace TopologicalSpace
open _root_.TopologicalSpace

/-- 设 `X` 为不可约拓扑空间。其维数由非空不可约闭子集组成的
严格链的长度的上确界转换为自然数得到。由
`r+1` 个子集组成的链的长度为 `r`。当 Krull 维数为无穷时，转换结果为 `0`。
不可约性排除了空空间的情形。 -/
@[nolint unusedArguments]
def dim (X : Type*) [TopologicalSpace X] [IrreducibleSpace X] : ℕ :=
  ((topologicalKrullDim X).unbotD 0).toNat

end TopologicalSpace

end

end OAI.Topology.Dimension.Basic
