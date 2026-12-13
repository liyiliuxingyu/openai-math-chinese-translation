/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license.
Authors: OpenAI
-/
import OAI.AlgebraicGeometry.CartierSections.FieldTopology
import OAI.AlgebraicGeometry.CartierSections.FieldRetraction
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

/-!
# 闭平展坐标图上单项式收缩映射的紧性

用于一致 Cartier 截面的局部代数。
-/

noncomputable section
open scoped BigOperators NNReal ENNReal

namespace CartierSections
section ClosedChartFieldTopology
universe u
local instance polynomialOrigin_isMaximal_topology {σ k : Type u} [Fintype σ] [Field k] :
    (MvPolynomial.idealOfVars σ k).IsMaximal :=
  polynomialOrigin_isMaximal

variable {σ k R A K : Type u} [Fintype σ] [Field k] [IsAlgClosed k]
  [CommRing R] [CommRing A] [IsLocalRing R] [IsLocalRing A] [IsNoetherianRing A]
  [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Algebra (MvPolynomial σ k) R] [Algebra (MvPolynomial σ k) A]
  [Algebra k A] [IsScalarTower k (MvPolynomial σ k) A]
  [Algebra R A] [IsScalarTower (MvPolynomial σ k) R A]
  [IsLocalization.AtPrime R (MvPolynomial.idealOfVars σ k)]
  [IsLocalHom (algebraMap R A)] [Algebra.FormallyUnramified R A]
  [Algebra.EssFiniteType R A] [Algebra.FormallyEtale (MvPolynomial σ k) A]

/-- 闭平展坐标图的单项式收缩映射随权重连续变化。 -/
lemma continuous_closedChartFieldRetraction_evaluations :
    Continuous (fun w : σ → NNReal => fun x : K =>
      closedChartFieldRetraction (σ := σ) (k := k) (R := R) (A := A) w x) :=
  continuous_expandedFractionValuation_evaluations
    (closedChartExpansion (σ := σ) (k := k) (R := R) (A := A))
    (closedChartExpansion_injective (σ := σ) (k := k) (R := R) (A := A))

/-- 闭平展坐标图的分式域上的归一化单项式收缩映射
在逐点求值拓扑下构成紧集。 -/
lemma isCompact_closedChartFieldRetraction_cone
    (a : σ → NNReal) (ha : ∀ i, 0 < a i) :
    IsCompact ((fun w : σ → NNReal => fun x : K =>
      closedChartFieldRetraction (σ := σ) (k := k) (R := R) (A := A) w x) ''
      normalizedWeights a) :=
  (isCompact_normalizedWeights a ha).image
    (continuous_closedChartFieldRetraction_evaluations
      (σ := σ) (k := k) (R := R) (A := A) (K := K))

end ClosedChartFieldTopology
end CartierSections

end

end OAI
