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
import HodgeConjecture.Definitions.Topology.Dimension.Basic

import HodgeConjecture.Mathlib.Topology.KrullDimension

namespace OAI.Topology.Dimension.BasicEq

open _root_.TopologicalSpace

/-!
# 不可约拓扑空间的维数

关于下述模块中各项定义的引理
`HodgeConjecture.Definitions.Topology.Dimension.Basic`。
-/

noncomputable section

namespace TopologicalSpace
open _root_.TopologicalSpace

attribute [local instance] specializationOrder in
/-- 在清醒空间上，特别是在概形上，维数可由点在特化关系下
所成链的长度计算。 -/
lemma dim_eq_krullDim (X : Type*) [TopologicalSpace X] [IrreducibleSpace X] [T0Space X]
    [QuasiSober X] : _root_.OAI.Topology.Dimension.Basic.TopologicalSpace.dim X = ((Order.krullDim X).unbotD 0).toNat := by
  rw [_root_.OAI.Topology.Dimension.Basic.TopologicalSpace.dim, _root_.OAI.Topology.Foundations.KrullDimension.topologicalKrullDim_eq_krullDim]

end TopologicalSpace

end

end OAI.Topology.Dimension.BasicEq
