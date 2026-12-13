/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Local.LocalHomology
import HodgeConjecture.Lemmas.AlgebraicGeometry.ClosedImmersion.HolomorphicCharts
import HodgeConjecture.Lemmas.AlgebraicTopology.LocalHomology.NormalProjectionOverlap

namespace OAI.AlgebraicGeometry.Cycle.SmoothPairCoclassOverlap

open _root_.AlgebraicGeometry

/-!
# 重叠区域上以光滑子空间为支撑的精确归一化上同调类

局部法向上同调类是固定的复法向上同调类
沿法坐标投影的拉回。借助全纯闭浸入的坐标图
可证明，这些上同调类在环境空间中充分小的公共
邻域上一致。
-/

noncomputable section

open _root_.CategoryTheory _root_.Topology _root_.TopologicalSpace
open _root_.OAI.AlgebraicTopology.Singular

section
namespace ComplexPoint

variable (X Y : Over (Spec ↧ℂ))
  (i : Y ⟶ X) (m d : ℕ)
  [SmoothOfRelativeDimension m Y.hom] [SmoothOfRelativeDimension d X.hom]
  [IsClosedImmersion i.left] (z : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint Y)

/-- 设 `i : Y → X` 是维数分别为 `m,d` 的光滑复概形之间的闭浸入。令 `S =
i(Y(ℂ))`，`c = d-m`。给定 `z ∈ Y(ℂ)` 及在 `i(z)` 处选定的法向坐标卡中的子集 `W`，
`H^{2c}(W,W \ S;ℚ)` 中的这个类是 `H^{2c}(ℂ^c,ℂ^c \ {0};ℚ)` 中某个类的拉回，
后者在复定向类上取值为 `1`。这里的空间对映射由法向坐标给出，
其零点集为 `S`。 -/
def _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.smoothClosedSupportChartCoclass (W : Set (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X))
    (hW : W ⊆ (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.closedImmersionHolomorphicFlatteningChart X Y i m d z).source) :
    _root_.OAI.AlgebraicTopology.Singular.Cohomology.RelativeCohomology ℚ (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.neighborhoodSupportComplementPair W
      -- `Y(ℂ) ⊆ X(ℂ)` 是闭浸入 `i` 的像。
      (Set.range (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map i)))
      -- `Y` 在 `X` 中的余维数的两倍。
      (2 * (d - m)) :=
  _root_.OAI.AlgebraicTopology.LocalHomology.NormalProjectionCoclass.Singular.chartNormalProjectionCoclass (Fin m → ℂ) (d - m)
    (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.closedImmersionHolomorphicFlatteningChart X Y i m d z)
    (Set.range (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map i))
    (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.closedImmersionHolomorphicFlatteningChart_mem_range_iff X Y i m d z) W hW

end ComplexPoint
end

end

end OAI.AlgebraicGeometry.Cycle.SmoothPairCoclassOverlap
