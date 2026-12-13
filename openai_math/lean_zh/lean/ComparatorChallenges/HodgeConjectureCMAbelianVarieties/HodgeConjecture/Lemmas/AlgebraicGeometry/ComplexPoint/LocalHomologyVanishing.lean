/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
import HodgeConjecture.Lemmas.AlgebraicTopology.LocalHomology.ChartFundamentalClassGenerator
import HodgeConjecture.Lemmas.AlgebraicTopology.LocalHomology.EuclideanVanishing
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Sheaf.ChainStalk

namespace OAI.AlgebraicGeometry.ComplexPoint.LocalHomologyVanishing

/-!
# 光滑复概形上局部同调的集中性

由邻域切除定理可知，压缩坐标图映射在各次局部同调上
均为同构。因而从欧氏空间局部同调的消没性可知，局部同调集中在
实维数 `2*d` 所对应的次数上。再由取茎的正合性得到相应的
同调层消没结论。
-/

noncomputable section

open _root_.CategoryTheory Limits _root_.TopologicalSpace

namespace AlgebraicTopology
open _root_.AlgebraicTopology
namespace Singular
open _root_.AlgebraicTopology
open _root_.OAI.AlgebraicTopology.Singular

/-- 复坐标空间的局部同调只可能在其复维数的两倍所对应的次数上非零。 -/
theorem standardComplexLocalHomology_isZero_of_ne (d n : ℕ) (hn : n ≠ 2 * d) :
    IsZero (_root_.OAI.AlgebraicTopology.Singular.Cohomology.RelativeHomology ℚ (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℂ d) n) :=
  (_root_.OAI.AlgebraicTopology.LocalHomology.EuclideanVanishing.Singular.standardLocalHomology_isZero_of_ne (d * 2) n (by omega)).of_iso
    ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeHomologyFunctor ℚ n).mapIso (_root_.OAI.AlgebraicTopology.LocalHomology.ComplexClass.Singular.standardComplexRealPairIso d))

end Singular
end AlgebraicTopology

end

end OAI.AlgebraicGeometry.ComplexPoint.LocalHomologyVanishing
