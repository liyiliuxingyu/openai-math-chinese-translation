/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import HodgeConjecture.Lemmas.AlgebraicGeometry.Stratification.ClosedFiltration
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.SingularLocusDimension
import HodgeConjecture.Lemmas.Topology.Dimension.ClosedSubset
import Mathlib.Topology.NoetherianSpace
import HodgeConjecture.Lemmas.AlgebraicGeometry.Stratification.Analytification
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.AffineRelativeDimension
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Open

import HodgeConjecture.Mathlib.CategoryTheory.ConcreteCategory.Notation

namespace OAI.AlgebraicGeometry.Cycle.ComponentSingularClosedFiltration

open _root_.AlgebraicGeometry

/-!
# 奇异分支局部化归纳所用的环境空间中的闭支撑

循环的整分支的奇异边界带有典范的有限约化光滑滤过。
各级滤过在环境代数簇中的像在代数拓扑和解析拓扑下均为闭集，
相邻两级之差则是光滑局部闭分层的复点集的像。
这些分层的局部相对维数严格小于 `d - p`，故它们在环境空间中的
法余维至少为 `p + 1`。
-/

noncomputable section

open _root_.CategoryTheory _root_.Topology _root_.TopologicalSpace

section

variable (X : Over (Spec ↧ℂ))
  [IsIntegral X.left] [Smooth X.hom] [_root_.OAI.AlgebraicGeometry.Foundations.ProjectiveSpaceIs.IsProjective X.hom] (x : X.left)

/-- 设 `X` 为 `ℂ` 上的光滑整射影概形，`Z` 为概形点
`x` 的约化闭包。从 `S₀ = Z_sing` 出发，在 `S_k` 所对应的约化概形中
去掉光滑点集，得到 `S_{k+1}`。这里给出自然数 `k` 所对应的
`Z` 的闭子集 `S_k`。 -/
abbrev cycleComponentSingularClosedFiltration (k : ℕ) : Closeds (_root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponent X.left x) :=
  _root_.OAI.AlgebraicGeometry.Stratification.Basic.reducedSmoothClosedFiltration (_root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponentι X.left x ≫ X.hom)
    (_root_.OAI.AlgebraicGeometry.Stratification.Basic.singularLocusClosed (_root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponentι X.left x ≫ X.hom)) k

/-- 设 `X` 为 `ℂ` 上的光滑整射影概形，`Z` 为概形点
`x` 的约化闭包。从 `S₀ = Z_sing` 出发，在 `S_k` 所对应的约化概形中
去掉光滑点集，得到 `S_{k+1}`。这里给出 `S_k` 的像，将其视为环境
概形 `X` 的闭子集。 -/
def cycleComponentSingularAmbientClosedFiltration (k : ℕ) : Closeds X.left :=
  ⟨_root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponentι X.left x '' (cycleComponentSingularClosedFiltration X x k : Set _),
    (_root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponentι X.left x).isClosedEmbedding.isClosedMap _
      (cycleComponentSingularClosedFiltration X x k).isClosed⟩

namespace ComplexPoint

/-- 设 `X` 为 `ℂ` 上的光滑整射影概形，`Z` 为概形点
`x` 的约化闭包。从 `S₀ = Z_sing` 出发，在 `S_k` 所对应的约化概形中
去掉光滑点集，得到 `S_{k+1}`。这里给出解析拓扑下的闭集 `S_k(ℂ) ⊆ X(ℂ)`，
它由底层概形点位于 `S_k` 中的所有复点组成。 -/
def _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.cycleComponentSingularAnalyticClosedFiltration (k : ℕ) : Closeds (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X) :=
  ⟨_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.underlying ⁻¹' (_root_.OAI.AlgebraicGeometry.Cycle.ComponentSingularClosedFiltration.cycleComponentSingularAmbientClosedFiltration X x k : Set X.left),
    (_root_.OAI.AlgebraicGeometry.Cycle.ComponentSingularClosedFiltration.cycleComponentSingularAmbientClosedFiltration X x k).isClosed.preimage
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.continuous_underlying_to_zariski X)⟩

/-- 设 `X` 为 `ℂ` 上的光滑整射影概形，`Z` 为概形点
`x` 的约化闭包。这里将光滑点集 `Z_reg` 视为 `ℂ` 上的概形，其结构
态射由它到 `Z` 再到 `X` 的包含映射诱导。 -/
abbrev _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.cycleComponentSmoothLocusOver : Over (Spec ↧ℂ) :=
  Over.mk (((_root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponentι X.left x ≫ X.hom).smoothLocus.ι ≫
    _root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponentι X.left x) ≫ X.hom)

instance _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.cycleComponentSmoothLocusOver_locallyOfFiniteType :
    LocallyOfFiniteType (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.cycleComponentSmoothLocusOver X x).hom := by
  change LocallyOfFiniteType
    (((_root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponentι X.left x ≫ X.hom).smoothLocus.ι ≫
      _root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponentι X.left x) ≫ X.hom)
  rw [Category.assoc]
  infer_instance

end ComplexPoint
end

end

end OAI.AlgebraicGeometry.Cycle.ComponentSingularClosedFiltration
