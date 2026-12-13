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
import Mathlib.Topology.Algebra.IsOpenUnits

namespace OAI.Topology.Algebra.IsOpenUnits

/-!
# 单位群为开集的幺半群

Mathlib 的 `IsOpenUnits M` 记录了 `Mˣ` 在 `M` 中是开集且带有子空间拓扑，
但尚未将其展开为实际使用的两个推论，即可逆元构成开集，
且在此集合上取逆是连续的。

这两个结论应收入 `Mathlib/Topology/Algebra/IsOpenUnits.lean`。待其收入后，
即可删除本文件。
-/

section

open _root_.Topology

lemma Set.range_units_val {M : Type*} [Monoid M] :
    Set.range (Units.val : Mˣ → M) = {x | IsUnit x} :=
  Set.ext fun _ ↦ ⟨fun ⟨u, hu⟩ ↦ hu ▸ u.isUnit, fun h ↦ ⟨h.unit, h.unit_spec⟩⟩

variable (M : Type*) [Monoid M] [TopologicalSpace M] [IsOpenUnits M]

/-- 在单位群为开集的幺半群中，可逆性是开条件。 -/
lemma isOpen_setOf_isUnit : IsOpen {x : M | IsUnit x} :=
  _root_.OAI.Topology.Algebra.IsOpenUnits.Set.range_units_val (M := M) ▸ IsOpenUnits.isOpenEmbedding_unitsVal.isOpen_range

variable {M} in
/-- 将已知可逆的元素视作单位群元素的映射是连续的。 -/
lemma continuous_isUnit_unit :
    Continuous fun x : {x : M | IsUnit x} ↦ x.2.unit :=
  IsOpenUnits.isOpenEmbedding_unitsVal.isInducing.continuous_iff.2 <| by
    simpa [Function.comp_def] using continuous_subtype_val

/-- 若带零幺半群的单位群为开集，则取逆运算在可逆元上连续。 -/
lemma continuousOn_ringInverse {M : Type*} [MonoidWithZero M] [TopologicalSpace M]
    [IsOpenUnits M] : ContinuousOn (Ring.inverse : M → M) {x | IsUnit x} := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine (Units.continuous_coe_inv.comp continuous_isUnit_unit).congr fun x ↦ ?_
  simp [← Ring.inverse_unit x.2.unit]

end

end OAI.Topology.Algebra.IsOpenUnits
