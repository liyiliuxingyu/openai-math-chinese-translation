/-
Copyright 2026 Paul Lezeau and The Formal Conjectures Authors.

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
import HodgeConjecture.Mathlib.Geometry.Convex.StdSimplexMetric

import Mathlib.AlgebraicTopology.SingularSet

namespace OAI.AlgebraicTopology.Singular.ExcisionLebesgue

/-!
本模块移植自 Paul Lezeau 在以下拉取请求中提供的相应文件，
即 `sphere-six-complex` 的拉取请求 #49，遵循 Apache-2.0 许可证。

# 沿奇异单纯形拉回覆盖的 Lebesgue 数

给定空间的一个开覆盖，每个奇异单纯形都将其拉回为定义域上
的开覆盖，而定义域是紧致的标准单纯形。本文件单独给出由此得到的 Lebesgue 数，
不依赖于重心细分的网格尺度估计。
-/

section

noncomputable section

open Set

section
section

/-- 沿单个奇异单纯形拉回开覆盖，所得开覆盖具有正的 Lebesgue 数。 -/
theorem singularSimplex_openCover_lebesgueNumber
    {ι : Type} (X : TopCat.{0}) (U : ι → Set X)
    (hUopen : ∀ i, IsOpen (U i)) (hUcover : ⋃ i, U i = Set.univ)
    (n : ℕ)
    (x : (TopCat.toSSet.obj X).obj
      (Opposite.op (SimplexCategory.mk n))) :
    ∃ δ > 0, ∀ w : Convexity.StdSimplex ℝ (Fin (n + 1)),
      ∃ i, Metric.ball w δ ⊆ (X.toSSetObjEquiv _ x) ⁻¹' U i := by
  let f := X.toSSetObjEquiv (Opposite.op (SimplexCategory.mk n)) x
  obtain ⟨δ, hδ, hLeb⟩ := lebesgue_number_lemma_of_metric
    (s := Set.univ) isCompact_univ
    (fun i ↦ (hUopen i).preimage f.continuous) (by
      intro w _
      rw [Set.mem_iUnion]
      have hw : f w ∈ ⋃ i, U i := by rw [hUcover]; exact Set.mem_univ _
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hw
      exact ⟨i, hi⟩)
  exact ⟨δ, hδ, fun w ↦ hLeb w (Set.mem_univ w)⟩

end
end

end
end

end OAI.AlgebraicTopology.Singular.ExcisionLebesgue
