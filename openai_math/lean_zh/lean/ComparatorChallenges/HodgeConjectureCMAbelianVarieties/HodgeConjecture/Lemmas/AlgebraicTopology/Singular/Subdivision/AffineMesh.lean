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
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Excision.CoverSmallQuasiIso

import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Excision.Lebesgue
import Mathlib.Analysis.Normed.Module.Convex

namespace OAI.AlgebraicTopology.Singular.SubdivisionAffineMesh

/-!
本模块移植自 Paul Lezeau 在
`sphere-six-complex` 的拉取请求 #49 中的相应文件，遵循 Apache-2.0 许可证。

# 仿射重心细分的网径估计

本文件证明小链论证所依据的定量几何估计。在标准 `n` 单纯形的
上确界度量下，与任意非空面构成的旗对应的仿射单纯形
的直径至多为 `n / (n + 1)`。证明使用了
`Singular.Subdivision.Affine` 中各面重心的精确坐标。

最后一个定理汇总了迭代细分所需的度量结论。给定紧度量空间的任意开覆盖，
若一族非空胞腔的直径依次以该因子的各次幂为上界，则这些胞腔最终
从属于该开覆盖。为了将这一抽象的胞腔族与链层面上的迭代联系起来，
需要追踪每个迭代仿射旗的细分历史。
这里特意将记录这些组合数据的工作与度量论证分开。
-/

section

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits PartialOrder Set Simplicial

section
section

/-- `n` 单纯形重心细分的经典网径收缩因子。 -/
noncomputable def barycentricContractionFactor (n : ℕ) : ℝ :=
  (n : ℝ) / (n + 1)

theorem barycentricContractionFactor_nonneg (n : ℕ) :
    0 ≤ barycentricContractionFactor n := by
  unfold barycentricContractionFactor
  positivity

theorem barycentricContractionFactor_lt_one (n : ℕ) :
    barycentricContractionFactor n < 1 := by
  unfold barycentricContractionFactor
  rw [div_lt_one (by positivity)]
  norm_num

/-- 在上确界度量下，正维非空标准单纯形的内蕴直径为一。 -/
theorem diam_univ_stdSimplex (n : ℕ) (hn : 1 ≤ n) :
    Metric.diam (Set.univ : Set (Convexity.StdSimplex ℝ (Fin (n + 1)))) = 1 := by
  let : Nontrivial (Fin (n + 1)) :=
    Fin.nontrivial_iff_two_le.mpr (Nat.add_le_add_right hn 1)
  calc
    Metric.diam (Set.univ : Set (Convexity.StdSimplex ℝ (Fin (n + 1)))) =
        Metric.diam (Set.range (fun x : Convexity.StdSimplex ℝ (Fin (n + 1)) =>
          (x.weights : Fin (n + 1) → ℝ))) :=
      (_root_.OAI.Geometry.Foundations.ConvexStdSimplexMetric.Convexity.StdSimplex.isometry_weights (Fin (n + 1))).diam_range.symm
    _ = 1 := Convexity.StdSimplex.diam_range_toFun_comp_weights_subset_closedBall_eq_one _

/-- 重心细分的网径因子的幂最终小于任意给定的正容差。 -/
theorem exists_barycentricContractionFactor_pow_lt
    (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, barycentricContractionFactor n ^ m < ε :=
  exists_pow_lt_of_lt_one hε (barycentricContractionFactor_lt_one n)

/-! ## 迭代仿射胞腔的细分历史 -/

/-- 标准 `n` 单纯形重心细分中的一个顶维旗。 -/
abbrev TopAffineFlag (n : ℕ) :=
  (SimplexCategory.sd.{0}.obj (SimplexCategory.mk n)).obj
    (Opposite.op (SimplexCategory.mk n))

/-- 由顶维旗的有限细分历史所描述的仿射胞腔映射。列表首项
为最新的（最内层的）细分胞腔，余下各项记录其父胞腔的细分历史。 -/
noncomputable def iteratedAffineCellMap (n : ℕ)
    (ancestry : List (TopAffineFlag n)) :
    C(Convexity.StdSimplex ℝ (Fin (n + 1)), Convexity.StdSimplex ℝ (Fin (n + 1))) :=
  match ancestry with
  | [] => ContinuousMap.id _
  | F :: ancestry =>
      (iteratedAffineCellMap n ancestry).comp (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.affineFlagContinuousMap n n F)

@[simp]
theorem iteratedAffineCellMap_nil (n : ℕ) :
    _root_.OAI.AlgebraicTopology.Singular.SubdivisionAffineMesh.iteratedAffineCellMap n [] = ContinuousMap.id _ :=
  rfl

@[simp]
theorem iteratedAffineCellMap_cons
    (n : ℕ) (F : TopAffineFlag n) (ancestry : List (TopAffineFlag n)) :
    _root_.OAI.AlgebraicTopology.Singular.SubdivisionAffineMesh.iteratedAffineCellMap n (F :: ancestry) =
      (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffineMesh.iteratedAffineCellMap n ancestry).comp
        (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.affineFlagContinuousMap n n F) :=
  rfl

/-! ## 链层面的最终结论 -/

/-- 仿射细分的迭代次数在复合下相加。这一同步恒等式
为将有限多个生成元各自的细分深度统一到同一个
深度提供了代数工具。 -/
theorem affineSingularSubdivisionIterate_add
    (X : TopCat) (m r : ℕ) :
    _root_.OAI.AlgebraicTopology.Singular.SubdivisionAffineIteration.affineSingularSubdivisionIterate X (m + r) =
      _root_.OAI.AlgebraicTopology.Singular.SubdivisionAffineIteration.affineSingularSubdivisionIterate X m ≫
        _root_.OAI.AlgebraicTopology.Singular.SubdivisionAffineIteration.affineSingularSubdivisionIterate X r := by
  induction r with
  | zero => simp
  | succ r ih =>
      rw [Nat.add_succ, _root_.OAI.AlgebraicTopology.Singular.SubdivisionAffineIteration.affineSingularSubdivisionIterate_succ, ih,
        _root_.OAI.AlgebraicTopology.Singular.SubdivisionAffineIteration.affineSingularSubdivisionIterate_succ, Category.assoc]

/-- 从几何结论过渡到小链的代数结论所需的精确像条件。只需
证明每条链经某次仿射细分迭代后，都落在相应次数的
小链包含映射的像中。 -/
theorem coverSmallAffineSubdivisionEventuallySmall_of_iterate_mem_range
    {iota : Type} (X : TopCat) (U : iota → Set X)
    (h : ∀ (n : ℕ) (x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.IntegralSingularChainComplexObj X).X n),
      ∃ m : ℕ, (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffineIteration.affineSingularSubdivisionIterate X m).f n x ∈
        Set.range ((_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallIntegralSingularChainInclusion X U).f n)) :
    ∀ (n : ℕ) (x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.IntegralSingularChainComplexObj X).X n),
      ∃ (m : ℕ) (y : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.CoverSmallIntegralSingularChainComplex X U).X n),
        (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallIntegralSingularChainInclusion X U).f n y =
          (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffineIteration.affineSingularSubdivisionIterate X m).f n x :=
  fun n x ↦ h n x

end
end

end
end

end OAI.AlgebraicTopology.Singular.SubdivisionAffineMesh
