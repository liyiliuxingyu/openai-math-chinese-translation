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
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.RelativePairExcision

import HodgeConjecture.Lemmas.AlgebraicTopology.LocalHomology.FundamentalClassGenerator
import HodgeConjecture.Lemmas.AlgebraicTopology.LocalHomology.PuncturedEuclidean

namespace OAI.AlgebraicTopology.LocalHomology.ChartFundamentalClassGenerator

/-!
# 坐标卡给出的局部基本类的生成性质

经压缩的复坐标卡给出从 `ℂ^d` 到其开像的同胚。在相对同调上，
它到环境空间及其去点子空间所成空间对的映射可分解为到该开像的同构
后接开邻域切除同构。因此，坐标卡诱导的映射是同构，
而转移所得的标准复局部类生成环境空间的整个局部同调群。
-/

noncomputable section

open _root_.CategoryTheory _root_.Topology

section
namespace Singular

variable {M : Type} [TopologicalSpace M]
variable (d : ℕ) (e : OpenPartialHomeomorph M (Fin d → ℂ)) (x : M)
  (hx : x ∈ e.source)

lemma chartModelEmbedding_range_eq_target :
    Set.range (_root_.OAI.AlgebraicTopology.LocalHomology.ChartFundamentalClass.Singular.chartModelEmbedding d e x hx) = (_root_.OAI.AlgebraicTopology.LocalHomology.ChartFundamentalClass.Singular.chartModelEmbedding d e x hx).target := by
  rw [← Set.image_univ, ← _root_.OAI.AlgebraicTopology.LocalHomology.ChartFundamentalClass.Singular.chartModelEmbedding_source d e x hx]
  exact (_root_.OAI.AlgebraicTopology.LocalHomology.ChartFundamentalClass.Singular.chartModelEmbedding d e x hx).image_source_eq_target

/-- 将压缩后的逆坐标映射视为到其开像的同胚。 -/
def chartModelTargetHomeomorph :
    (Fin d → ℂ) ≃ₜ (_root_.OAI.AlgebraicTopology.LocalHomology.ChartFundamentalClass.Singular.chartModelEmbedding d e x hx).target :=
  ((_root_.OAI.AlgebraicTopology.LocalHomology.ChartFundamentalClass.Singular.chartModelEmbedding d e x hx).isOpenEmbedding
      (_root_.OAI.AlgebraicTopology.LocalHomology.ChartFundamentalClass.Singular.chartModelEmbedding_source d e x hx)).isEmbedding.toHomeomorph |>.trans
    (Homeomorph.setCongr (chartModelEmbedding_range_eq_target d e x hx))

@[simp]
lemma chartModelTargetHomeomorph_apply_val (y : Fin d → ℂ) :
    (chartModelTargetHomeomorph d e x hx y).1 = _root_.OAI.AlgebraicTopology.LocalHomology.ChartFundamentalClass.Singular.chartModelEmbedding d e x hx y :=
  rfl

variable [T1Space M]

omit [T1Space M] in
/-- 对任意复维数，带定向的标准复局部类都生成相应的
局部同调群。 -/
lemma span_standardComplexLocalClass_eq_top_for_chart :
    Submodule.span ℚ {_root_.OAI.AlgebraicTopology.LocalHomology.ComplexClass.Singular.standardComplexLocalClass ℚ d} = ⊤ := by
  cases d with
  | zero => exact _root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClassGenerator.Singular.span_standardComplexLocalClass_zero_eq_top
  | succ n =>
      rw [_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClassGenerator.Singular.span_standardComplexLocalClass_eq_top_iff]
      have hdeg : (n + 1) * 2 = n * 2 + 2 := by lia
      rw [hdeg]
      exact _root_.OAI.AlgebraicTopology.LocalHomology.PuncturedEuclidean.Singular.span_standardLocalClass_add_two_eq_top (n * 2)

/-- 标准复定向局部类在任意复维数下均非零。 -/
lemma standardComplexLocalClass_ne_zero_for_chart :
    _root_.OAI.AlgebraicTopology.LocalHomology.ComplexClass.Singular.standardComplexLocalClass ℚ d ≠ 0 := by
  rw [_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClassGenerator.Singular.standardComplexLocalClass_ne_zero_iff]
  by_cases hd : d = 0
  · subst d
    exact _root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClassGenerator.Singular.standardLocalClass_zero_ne_zero
  · exact _root_.OAI.AlgebraicTopology.LocalHomology.PuncturedEuclidean.Singular.standardLocalClass_ne_zero_of_pos (d * 2)
      (Nat.mul_pos (Nat.pos_of_ne_zero hd) (by norm_num))

end Singular
end

end

end OAI.AlgebraicTopology.LocalHomology.ChartFundamentalClassGenerator
