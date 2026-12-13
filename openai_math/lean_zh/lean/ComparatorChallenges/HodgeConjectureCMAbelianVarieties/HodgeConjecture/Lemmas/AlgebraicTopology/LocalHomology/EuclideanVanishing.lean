/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import HodgeConjecture.Lemmas.AlgebraicTopology.LocalHomology.PuncturedEuclidean
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.HomologyZeroNaturality
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Analysis.Normed.Module.Connected

namespace OAI.AlgebraicTopology.LocalHomology.EuclideanVanishing

/-!
# 欧氏空间局部同调随维数的消失性

这些消失性结论利用了仿射边界的链同伦等价
以及归一化单纯链的维数界。要证明具体构造的相对链层
仅在定向次数上可能有非零上同调，需要先得到这些结论。
-/

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.HomologicalComplex
open scoped Simplicial

section
namespace Singular

/-- 在严格低于相应球面维数的正次数上，归一化边界复形
是正合的，因为所涉及的三个群与完整单纯形的相应三个群一致。 -/
theorem standardSphereSucc_normalizedChains_exactAt_of_lt
    (n k : ℕ) (hk : k ≠ 0) (hlt : k < n + 1) :
    (_root_.OAI.AlgebraicTopology.LocalHomology.SphereSimplicial.Singular.standardSphereSuccNormalizedRationalChains n).ExactAt k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  let f := SSet.normalizedChainComplexMap
    (SSet.boundary (n + 2) : SSet.Subcomplex (Δ[n + 2] : SSet.{0})).ι
      (ModuleCat.of ℚ ℚ)
  let : IsIso (f.f (m + 2)) :=
    (_root_.OAI.AlgebraicTopology.LocalHomology.SphereSimplicial.Singular.standardSphereSuccNormalizedChainsXIsoStandard n (m + 2) (by omega)).isIso_hom
  let : IsIso (f.f (m + 1)) :=
    (_root_.OAI.AlgebraicTopology.LocalHomology.SphereSimplicial.Singular.standardSphereSuccNormalizedChainsXIsoStandard n (m + 1) (by omega)).isIso_hom
  let : IsIso (f.f m) :=
    (_root_.OAI.AlgebraicTopology.LocalHomology.SphereSimplicial.Singular.standardSphereSuccNormalizedChainsXIsoStandard n m (by omega)).isIso_hom
  let φ := (shortComplexFunctor' (ModuleCat ℚ) (ComplexShape.down ℕ)
    (m + 2) (m + 1) m).map f
  let : IsIso φ.τ₁ := by dsimp [φ, shortComplexFunctor']; infer_instance
  let : IsIso φ.τ₂ := by dsimp [φ, shortComplexFunctor']; infer_instance
  let : IsIso φ.τ₃ := by dsimp [φ, shortComplexFunctor']; infer_instance
  let : IsIso φ := ShortComplex.isIso_of_isIso φ
  have hfull := ShortComplex.exact_of_iso
    ((_root_.OAI.AlgebraicTopology.LocalHomology.SphereSimplicial.Singular.standardSimplexSuccNormalizedRationalChains n).isoSc'
      (m + 2) (m + 1) m (by simp) (by simp))
    (_root_.OAI.AlgebraicTopology.LocalHomology.SphereSimplicial.Singular.standardSimplexSucc_normalizedChains_exactAt n (m + 1) (by omega))
  exact ShortComplex.exact_of_iso
    ((_root_.OAI.AlgebraicTopology.LocalHomology.SphereSimplicial.Singular.standardSphereSuccNormalizedRationalChains n).isoSc'
      (m + 2) (m + 1) m (by simp) (by simp)).symm
    (ShortComplex.exact_of_iso (asIso φ).symm hfull)

/-- 去心实空间在严格低于球面维数的正次数上的同调为零。 -/
theorem standardPuncturedHomology_isZero_of_lt (d k : ℕ)
    (hk : k ≠ 0) (hlt : k + 1 < d) :
    IsZero (_root_.OAI.AlgebraicTopology.Singular.Cohomology.Homology ℚ (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd k) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  have hnorm := standardSphereSucc_normalizedChains_exactAt_of_lt n k hk (by omega)
  have hchains := (exactAt_iff_of_quasiIsoAt
    ((∂Δ[n + 2] : SSet.{0}).toNormalizedChainComplex (ModuleCat.of ℚ ℚ)) k).mpr hnorm
  exact hchains.isZero_homology.of_iso
    ((_root_.OAI.AlgebraicTopology.LocalHomology.PuncturedEuclidean.Singular.standardAffineBoundaryChainHomotopyEquiv (n + 2)).toHomologyIso k).symm

/-- 去心的 `d` 维实空间在次数至少为 `d` 时的同调为零，
包括去心后为空集的零维情形。 -/
theorem standardPuncturedHomology_isZero_of_dimension_le (d k : ℕ) (hk : d ≤ k) :
    IsZero (_root_.OAI.AlgebraicTopology.Singular.Cohomology.Homology ℚ (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd k) := by
  exact ((∂Δ[d] : SSet.{0}).isZero_homology_of_hasDimensionLT
    (ModuleCat.of ℚ ℚ) k d hk).of_iso
      ((_root_.OAI.AlgebraicTopology.LocalHomology.PuncturedEuclidean.Singular.standardAffineBoundaryChainHomotopyEquiv d).toHomologyIso k).symm

/-- `d` 维实空间在高于 `d` 次的局部同调均为零，
包括零维空间的一次局部同调。 -/
theorem standardLocalHomology_isZero_of_dimension_lt (d k : ℕ) (hk : d < k) :
    IsZero (_root_.OAI.AlgebraicTopology.Singular.Cohomology.RelativeHomology ℚ (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d) k) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  exact (_root_.OAI.AlgebraicTopology.LocalHomology.Euclidean.Singular.relativeSingular_homology_exact_relative (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d)
    n).isZero_of_both_isZero (_root_.OAI.AlgebraicTopology.LocalHomology.Euclidean.Singular.standardRealModel_homology_isZero d (n + 1) (by omega))
    (standardPuncturedHomology_isZero_of_dimension_le d n (by omega))

/-- 正维去心欧氏空间非空。 -/
theorem puncturedPair_nonempty (d : ℕ) (hd : 0 < d) :
    Nonempty (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd := by
  refine ⟨⟨fun _ ↦ 1, ?_⟩⟩
  intro h
  have := congrFun h ⟨0, hd⟩
  norm_num at this

/-- 当实维数大于一时，去心欧氏空间道路连通。 -/
theorem puncturedPair_pathConnectedSpace (d : ℕ) (hd : 1 < d) :
    PathConnectedSpace (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd := by
  apply isPathConnected_iff_pathConnectedSpace.mp
  apply isPathConnected_compl_singleton_of_one_lt_rank
  simpa only [rank_fun', Fintype.card_fin] using
    (show (1 : Cardinal) < (d : Cardinal) from by exact_mod_cast hd)

/-- 若空间对中的子空间非空且环境空间道路连通，
则零次相对同调为零。 -/
theorem relativeHomology_zero_isZero_of_pathConnected (P : TopPair)
    [Nonempty P.snd] [PathConnectedSpace P.fst] :
    IsZero (_root_.OAI.AlgebraicTopology.Singular.Cohomology.RelativeHomology ℚ P 0) := by
  apply HomologicalComplex.ExactAt.isZero_homology
  refine (_root_.OAI.AlgebraicTopology.Singular.CohomologyTo.relativeChainShortComplex_shortExact ℚ P).exactAt_X₃ 0 ?_ ?_
  · exact _root_.OAI.AlgebraicTopology.Singular.HomologyZeroNaturality.TopCat.singularHomologyMap_zero_epi (X := P.snd) (Y := P.fst)
      P.map (ModuleCat.of ℚ ℚ)
  · intro j hj
    simp [ComplexShape.down_Rel] at hj

/-- 实维数为正时，零次局部同调为零。 -/
theorem standardLocalHomology_zero_isZero (d : ℕ) (hd : 0 < d) :
    IsZero (_root_.OAI.AlgebraicTopology.Singular.Cohomology.RelativeHomology ℚ (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d) 0) := by
  let : Nonempty (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd := puncturedPair_nonempty d hd
  let : PathConnectedSpace (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).fst :=
    inferInstanceAs (PathConnectedSpace (Fin d → ℝ))
  exact relativeHomology_zero_isZero_of_pathConnected (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d)

/-- 实维数大于一时，一次局部同调为零。 -/
theorem standardLocalHomology_one_isZero (d : ℕ) (hd : 1 < d) :
    IsZero (_root_.OAI.AlgebraicTopology.Singular.Cohomology.RelativeHomology ℚ (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d) 1) := by
  let : PathConnectedSpace (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd :=
    puncturedPair_pathConnectedSpace d hd
  let : PathConnectedSpace (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).fst :=
    inferInstanceAs (PathConnectedSpace (Fin d → ℝ))
  apply HomologicalComplex.ExactAt.isZero_homology
  refine (_root_.OAI.AlgebraicTopology.Singular.CohomologyTo.relativeChainShortComplex_shortExact ℚ (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d)).exactAt_X₃ 1 ?_ ?_
  · exact (_root_.OAI.AlgebraicTopology.LocalHomology.Euclidean.Singular.standardRealModel_homology_isZero d 1 (by omega)).epi _
  · intro j hj
    have hj0 : j = 0 := by simpa [ComplexShape.down_Rel] using hj
    subst j
    let : IsIso (HomologicalComplex.homologyMap
        ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.chainPairFunctor ℚ).obj (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d)).hom 0) :=
      _root_.OAI.AlgebraicTopology.Singular.HomologyZeroNaturality.TopCat.singularHomologyMap_zero_isIso
        (X := (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd) (Y := (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).fst)
        (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).map (ModuleCat.of ℚ ℚ)
    change Mono (HomologicalComplex.homologyMap
      ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.chainPairFunctor ℚ).obj (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d)).hom 0)
    infer_instance

/-- 实坐标空间在次数不等于其实维数时的局部同调均为零，
包括零次和一次这两个端点情形。 -/
theorem standardLocalHomology_isZero_of_ne (d k : ℕ) (hk : k ≠ d) :
    IsZero (_root_.OAI.AlgebraicTopology.Singular.Cohomology.RelativeHomology ℚ (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d) k) := by
  rcases lt_or_gt_of_ne hk with hlt | hgt
  · rcases k with _ | _ | n
    · exact standardLocalHomology_zero_isZero d hlt
    · exact standardLocalHomology_one_isZero d hlt
    · exact
        (_root_.OAI.AlgebraicTopology.LocalHomology.Euclidean.Singular.relativeSingular_homology_exact_relative (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d)
          (n + 1)).isZero_of_both_isZero (_root_.OAI.AlgebraicTopology.LocalHomology.Euclidean.Singular.standardRealModel_homology_isZero d (n + 2) (by omega))
          (standardPuncturedHomology_isZero_of_lt d (n + 1) (by omega) (by omega))
  · exact standardLocalHomology_isZero_of_dimension_lt d k hgt

end Singular
end

end

end OAI.AlgebraicTopology.LocalHomology.EuclideanVanishing
