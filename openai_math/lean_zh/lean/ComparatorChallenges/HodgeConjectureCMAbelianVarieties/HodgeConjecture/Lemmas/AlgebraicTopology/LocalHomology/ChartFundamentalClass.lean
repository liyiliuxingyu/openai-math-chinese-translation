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
import HodgeConjecture.Definitions.AlgebraicTopology.LocalHomology.ComplexClass
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

namespace OAI.AlgebraicTopology.LocalHomology.ChartFundamentalClass

/-!
# 由复坐标卡构造局部基本类

本文件将 `ℂ^d` 中显式给出的标准类转移到配有复坐标卡的
拓扑空间中的一点处。在坐标卡的像内选取以该点的坐标为中心的
开球。用 Mathlib 中的径向同胚将整个 `ℂ^d` 压缩到此球内，随后
应用坐标卡的逆映射，得到进入原空间的开嵌入。由此诱导的去心空间对映射将
标准复局部类映到该点处的局部同调群中。

这一构造同时确定了支撑集和复定向。只需给出一张
坐标卡并证明该点属于其定义域，无须将基本类或定向类
作为输入数据。
-/

noncomputable section

open _root_.CategoryTheory _root_.Topology

section
namespace Singular

variable {M : Type} [TopologicalSpace M] (d : ℕ)

/-- 用于定义 `x` 处局部同调的空间对 `(M, M ∖ {x})`。 -/
abbrev pointComplementPair (x : M) : TopPair :=
  TopPair.ofSubset (X := TopCat.of M) ({x}ᶜ : Set M)

variable (e : OpenPartialHomeomorph M (Fin d → ℂ)) (x : M) (hx : x ∈ e.source)

/-- 使相应坐标球包含于坐标卡的像内的一个正半径。 -/
def chartRadius : ℝ :=
  Classical.choose (Metric.isOpen_iff.mp e.open_target (e x) (e.map_source hx))

lemma chartRadius_pos : 0 < chartRadius d e x hx :=
  (Classical.choose_spec
    (Metric.isOpen_iff.mp e.open_target (e x) (e.map_source hx))).1

lemma ball_chartRadius_subset :
    Metric.ball (e x) (chartRadius d e x hx) ⊆ e.target :=
  (Classical.choose_spec
    (Metric.isOpen_iff.mp e.open_target (e x) (e.map_source hx))).2

/-- 将 `ℂ^d` 压缩到坐标球内，再应用坐标卡的逆映射
所得的开嵌入。 -/
def chartModelEmbedding : OpenPartialHomeomorph (Fin d → ℂ) M :=
  (OpenPartialHomeomorph.univBall (e x) (chartRadius d e x hx)).trans e.symm

lemma chartModelEmbedding_source :
    (chartModelEmbedding d e x hx).source = Set.univ := by
  ext y
  simp only [chartModelEmbedding, OpenPartialHomeomorph.trans_source,
    OpenPartialHomeomorph.univBall_source, Set.mem_inter_iff, Set.mem_univ,
    true_and, Set.mem_preimage, OpenPartialHomeomorph.symm_source]
  refine ⟨fun _ => trivial, fun _ => ?_⟩
  apply ball_chartRadius_subset d e x hx
  rw [← OpenPartialHomeomorph.univBall_target (e x) (chartRadius_pos d e x hx)]
  exact (OpenPartialHomeomorph.univBall (e x) (chartRadius d e x hx)).map_source (by simp)

@[simp]
lemma chartModelEmbedding_zero : chartModelEmbedding d e x hx 0 = x := by
  rw [chartModelEmbedding, OpenPartialHomeomorph.trans_apply,
    OpenPartialHomeomorph.univBall_apply_zero]
  exact e.left_inv hx

end Singular
end

end

end OAI.AlgebraicTopology.LocalHomology.ChartFundamentalClass
