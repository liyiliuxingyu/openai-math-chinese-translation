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
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.Compactness.Paracompact

namespace OAI.Topology.Foundations.ChartedSpaceParacompact

open _root_.TopologicalSpace

/-!
# 带坐标图的紧空间的遗传仿紧性

若带坐标图的紧 Hausdorff 空间的模型空间局部紧且满足第二可数性公理，
则它具有遗传仿紧性，特别地，其每个开子集都仿紧。这使紧解析流形上的
层论比较可用于每一个开子集，
适用范围从全空间扩展到所有开集。
-/

section

universe u

namespace TopologicalSpace
open _root_.TopologicalSpace

/-- 若带坐标图的紧 Hausdorff 空间的模型空间局部紧且
第二可数，则其每个开子集都仿紧。这是紧解析流形的论证中所需的
遗传仿紧性。 -/
theorem opens_paracompactSpace_of_compact_chartedSpace
    {H M : Type u} [TopologicalSpace H] [TopologicalSpace M]
    [ChartedSpace H M] [SecondCountableTopology H] [LocallyCompactSpace H]
    [CompactSpace M] [T2Space M] (U : Opens M) :
    ParacompactSpace U := by
  let : SigmaCompactSpace M := inferInstance
  let : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact H M
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  let : SigmaCompactSpace U := inferInstance
  infer_instance

end TopologicalSpace

end

end OAI.Topology.Foundations.ChartedSpaceParacompact
