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

namespace OAI.Topology.Foundations.KrullDimension

section

attribute [local instance] specializationOrder in
/-- 在清醒空间中，Krull 维数由特化序下的点链长度决定。 -/
lemma topologicalKrullDim_eq_krullDim (X : Type*) [TopologicalSpace X] [T0Space X]
    [QuasiSober X] : topologicalKrullDim X = Order.krullDim X :=
  Order.krullDim_eq_of_orderIso irreducibleSetEquivPoints

end

end OAI.Topology.Foundations.KrullDimension
