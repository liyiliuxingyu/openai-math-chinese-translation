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
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate

import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.AlgebraicTopology.ExtraDegeneracy

namespace OAI.AlgebraicTopology.LocalHomology.SphereSimplicial

/-!
# 单纯球面的有理系数最高维同调

本文件计算每个正维标准单纯形的边界的有理系数
单纯最高维同调。证明将低于最高维的归一化链与
完整单纯形的相应链作比较，并利用后者的额外退化映射。
-/

noncomputable section

open _root_.CategoryTheory Limits Simplicial _root_.HomologicalComplex
open scoped Simplicial

section
namespace Singular

/-- 标准 `(n + 2)` 维单纯形的归一化有理系数链。 -/
abbrev standardSimplexSuccNormalizedRationalChains (n : ℕ) :
    ChainComplex (ModuleCat ℚ) ℕ :=
  (Δ[n + 2] : SSet.{0}).normalizedChainComplex (ModuleCat.of ℚ ℚ)

/-- 标准 `(n + 2)` 维单纯形的边界的归一化有理系数链。该边界的
几何实现是一个 `(n + 1)` 维球面。 -/
abbrev standardSphereSuccNormalizedRationalChains (n : ℕ) :
    ChainComplex (ModuleCat ℚ) ℕ :=
  (∂Δ[n + 2] : SSet.{0}).normalizedChainComplex (ModuleCat.of ℚ ℚ)

/-- 标准单纯形的归一化链复形在每个正次数上都正合。 -/
lemma standardSimplexSucc_normalizedChains_exactAt (n k : ℕ) (hk : k ≠ 0) :
    (standardSimplexSuccNormalizedRationalChains n).ExactAt k := by
  let ed := (SSet.Augmented.StandardSimplex.extraDegeneracy
    (SimplexCategory.mk (n + 2))).map ((sigmaConst.obj (ModuleCat.of ℚ ℚ)))
  let e := ed.homotopyEquiv
  have hchains : ((Δ[n + 2] : SSet.{0}).chainComplex
      (ModuleCat.of ℚ ℚ)).ExactAt k :=
    (exactAt_iff_of_quasiIsoAt e.hom k).mpr (exactAt_single_obj _ _ _ _ hk)
  exact (exactAt_iff_of_quasiIsoAt
    ((Δ[n + 2] : SSet.{0}).toNormalizedChainComplex (ModuleCat.of ℚ ℚ)) k).mp hchains

/-- 在低于 `n + 2` 维时，将完整标准单纯形的非退化单纯形视为
其边界中的单纯形。 -/
def standardSimplexSuccNormalizedChainsToBoundary (n k : ℕ) (hk : k < n + 2) :
    (standardSimplexSuccNormalizedRationalChains n).X k ⟶
      (standardSphereSuccNormalizedRationalChains n).X k :=
  ((Δ[n + 2] : SSet.{0}).isColimitCofanNormalizedChainComplex
    (ModuleCat.of ℚ ℚ) k).desc
      (Cofan.mk _ (fun x ↦
        (∂Δ[n + 2] : SSet.{0}).ιNormalizedChainComplex
          ⟨x.1, by rw [SSet.boundary_obj_eq_univ k (n + 2) hk]; trivial⟩))

lemma ιNormalizedChainComplex_standardSimplexSuccNormalizedChainsToBoundary
    (n k : ℕ) (hk : k < n + 2)
    (x : (Δ[n + 2] : SSet.{0}).obj (Opposite.op (SimplexCategory.mk k)))
    (hx : x ∈ (Δ[n + 2] : SSet.{0}).nonDegenerate k) :
    (Δ[n + 2] : SSet.{0}).ιNormalizedChainComplex x ≫
        standardSimplexSuccNormalizedChainsToBoundary n k hk =
      (∂Δ[n + 2] : SSet.{0}).ιNormalizedChainComplex
        ⟨x, by rw [SSet.boundary_obj_eq_univ k (n + 2) hk]; trivial⟩ :=
  ((Δ[n + 2] : SSet.{0}).isColimitCofanNormalizedChainComplex
    (ModuleCat.of ℚ ℚ) k).fac
      (Cofan.mk _ (fun x ↦
        (∂Δ[n + 2] : SSet.{0}).ιNormalizedChainComplex
          ⟨x.1, by rw [SSet.boundary_obj_eq_univ k (n + 2) hk]; trivial⟩)) ⟨x, hx⟩

/-- 在低于最高维的各维中，标准单纯形与其边界的归一化链群相同。 -/
def standardSphereSuccNormalizedChainsXIsoStandard
    (n k : ℕ) (hk : k < n + 2) :
    (standardSphereSuccNormalizedRationalChains n).X k ≅
      (standardSimplexSuccNormalizedRationalChains n).X k where
  hom := (SSet.normalizedChainComplexMap
    (SSet.boundary (n + 2) : SSet.Subcomplex (Δ[n + 2] : SSet.{0})).ι
      (ModuleCat.of ℚ ℚ)).f k
  inv := standardSimplexSuccNormalizedChainsToBoundary n k hk
  hom_inv_id := by
    apply (∂Δ[n + 2] : SSet.{0}).normalizedChainComplex_hom_ext
    intro x hx
    rw [← Category.assoc, SSet.ι_normalizedChainComplexMap_f, Category.comp_id]
    have hx' : x.1 ∈ (Δ[n + 2] : SSet.{0}).nonDegenerate k := by
      rwa [← (SSet.boundary (n + 2)).mem_nonDegenerate_iff x]
    convert ιNormalizedChainComplex_standardSimplexSuccNormalizedChainsToBoundary
      n k hk x.1 hx' using 1 <;> try rfl
  inv_hom_id := by
    apply (Δ[n + 2] : SSet.{0}).normalizedChainComplex_hom_ext
    intro x hx
    rw [← Category.assoc, Category.comp_id]
    rw [ιNormalizedChainComplex_standardSimplexSuccNormalizedChainsToBoundary n k hk x hx]
    calc
      _ = (Δ[n + 2] : SSet.{0}).ιNormalizedChainComplex
          (((SSet.boundary (n + 2) : SSet.Subcomplex (Δ[n + 2] : SSet.{0})).ι).app _
            ⟨x, by rw [SSet.boundary_obj_eq_univ k (n + 2) hk]; trivial⟩) :=
        SSet.ι_normalizedChainComplexMap_f
          (f := (SSet.boundary (n + 2) : SSet.Subcomplex (Δ[n + 2] : SSet.{0})).ι)
          (R := ModuleCat.of ℚ ℚ) _
      _ = _ := by congr

/-- 边界的最高维循环群与完整标准单纯形在该维的循环群相同。 -/
def standardSphereSuccTopCyclesIsoStandardSimplexSuccTopCycles (n : ℕ) :
    kernel ((standardSphereSuccNormalizedRationalChains n).d (n + 1) n) ≅
      kernel ((standardSimplexSuccNormalizedRationalChains n).d (n + 1) n) :=
  let f := SSet.normalizedChainComplexMap
    (SSet.boundary (n + 2) : SSet.Subcomplex (Δ[n + 2] : SSet.{0})).ι
      (ModuleCat.of ℚ ℚ)
  let eTop := standardSphereSuccNormalizedChainsXIsoStandard n (n + 1) (by lia)
  let eBelow := standardSphereSuccNormalizedChainsXIsoStandard n n (by lia)
  letI : IsIso (f.f (n + 1)) := eTop.isIso_hom
  letI : IsIso (f.f n) := eBelow.isIso_hom
  let φ := (shortComplexFunctor' (ModuleCat ℚ) (ComplexShape.down ℕ)
    (n + 2) (n + 1) n).map f
  letI : IsIso φ.τ₂ := by
    dsimp [φ, shortComplexFunctor']
    infer_instance
  letI : IsIso φ.τ₃ := by
    dsimp [φ, shortComplexFunctor']
    infer_instance
  ((standardSphereSuccNormalizedRationalChains n).sc'
      (n + 2) (n + 1) n).cyclesIsoKernel.symm ≪≫
    asIso (ShortComplex.cyclesMap φ) ≪≫
      ((standardSimplexSuccNormalizedRationalChains n).sc'
        (n + 2) (n + 1) n).cyclesIsoKernel

/-- 标准单纯形的最高维归一化链群典范地同构于一维向量空间。 -/
def standardSimplexSuccNormalizedChainsXTopIsoRat (n : ℕ) :
    (standardSimplexSuccNormalizedRationalChains n).X (n + 2) ≅ ModuleCat.of ℚ ℚ :=
  let top : (Δ[n + 2] : SSet.{0}).nonDegenerate (n + 2) :=
    ⟨SSet.stdSimplex.objEquiv.symm (𝟙 (SimplexCategory.mk (n + 2))),
      SSet.stdSimplex.objEquiv_symm_id_mem_nonDegenerate (n + 2)⟩
  letI : Unique ((Δ[n + 2] : SSet.{0}).nonDegenerate (n + 2)) :=
    { default := top
      uniq := fun x ↦ by
        apply Subtype.ext
        have hx' : x.1 ∈
            ({SSet.stdSimplex.objEquiv.symm (𝟙 (SimplexCategory.mk (n + 2)))} :
              Set ((Δ[n + 2] : SSet.{0}).obj
                (Opposite.op (SimplexCategory.mk (n + 2))))) := by
          rw [← SSet.stdSimplex.nonDegenerate_top_dim]
          exact x.2
        simpa [top] using hx' }
  IsColimit.coconePointUniqueUpToIso
    ((Δ[n + 2] : SSet.{0}).isColimitCofanNormalizedChainComplex
      (ModuleCat.of ℚ ℚ) (n + 2))
    (Cofan.isColimitMkOfUnique (Iso.refl (ModuleCat.of ℚ ℚ))
      ((Δ[n + 2] : SSet.{0}).nonDegenerate (n + 2)))

/-- 完整标准单纯形的最高维微分是单态射。 -/
lemma standardSimplexSucc_normalized_d_top_mono (n : ℕ) :
    Mono ((standardSimplexSuccNormalizedRationalChains n).d (n + 2) (n + 1)) := by
  have hTop := standardSimplexSucc_normalizedChains_exactAt n (n + 2) (by lia)
  have hTop' : ((standardSimplexSuccNormalizedRationalChains n).sc'
      (n + 3) (n + 2) (n + 1)).Exact :=
    ShortComplex.exact_of_iso
      ((standardSimplexSuccNormalizedRationalChains n).isoSc'
        (n + 3) (n + 2) (n + 1) (by simp) (by simp)) hTop
  have hAbove : IsZero ((standardSimplexSuccNormalizedRationalChains n).X (n + 3)) :=
    (Δ[n + 2] : SSet.{0}).isZero_normalizedChainComplex_X_of_hasDimensionLT
      (ModuleCat.of ℚ ℚ) (n + 3) (n + 3)
  exact hTop'.mono_g (hAbove.eq_of_src _ _)

/-- 由正合性可将完整标准单纯形的最高维链群与低一维的
循环群等同起来。 -/
def standardSimplexSuccNormalizedChainsXTopIsoTopCycles (n : ℕ) :
    (standardSimplexSuccNormalizedRationalChains n).X (n + 2) ≅
      kernel ((standardSimplexSuccNormalizedRationalChains n).d (n + 1) n) :=
  letI : Mono ((standardSimplexSuccNormalizedRationalChains n).d (n + 2) (n + 1)) :=
    standardSimplexSucc_normalized_d_top_mono n
  have h := standardSimplexSucc_normalizedChains_exactAt n (n + 1) (by lia)
  have h' : ((standardSimplexSuccNormalizedRationalChains n).sc'
      (n + 2) (n + 1) n).Exact :=
    ShortComplex.exact_of_iso
      ((standardSimplexSuccNormalizedRationalChains n).isoSc'
        (n + 2) (n + 1) n (by simp) (by simp)) h
  letI : Mono ((standardSimplexSuccNormalizedRationalChains n).sc'
      (n + 2) (n + 1) n).f := standardSimplexSucc_normalized_d_top_mono n
  IsLimit.conePointUniqueUpToIso h'.fIsKernel
    (limit.isLimit (parallelPair
      ((standardSimplexSuccNormalizedRationalChains n).d (n + 1) n) 0))

/-- 标准单纯球面的最高维归一化循环群是一维的。 -/
def standardSphereSuccTopCyclesIsoRat (n : ℕ) :
    kernel ((standardSphereSuccNormalizedRationalChains n).d (n + 1) n) ≅
      ModuleCat.of ℚ ℚ :=
  standardSphereSuccTopCyclesIsoStandardSimplexSuccTopCycles n ≪≫
    (standardSimplexSuccNormalizedChainsXTopIsoTopCycles n).symm ≪≫
      standardSimplexSuccNormalizedChainsXTopIsoRat n

/-- 边界的归一化链复形在高于其最高维的次数上各群均为零。 -/
lemma standardSphereSucc_normalizedChains_aboveTop_isZero (n : ℕ) :
    IsZero ((standardSphereSuccNormalizedRationalChains n).X (n + 2)) :=
  (∂Δ[n + 2] : SSet.{0}).isZero_normalizedChainComplex_X_of_hasDimensionLT
    (ModuleCat.of ℚ ℚ) (n + 2) (n + 2)

/-- 标准单纯形边界的最高维归一化同调群就是它的最高维循环群。 -/
def standardSphereSuccNormalizedHomologyTopIsoTopCycles (n : ℕ) :
    (standardSphereSuccNormalizedRationalChains n).homology (n + 1) ≅
      kernel ((standardSphereSuccNormalizedRationalChains n).d (n + 1) n) :=
  let K := standardSphereSuccNormalizedRationalChains n
  let S := K.sc' (n + 2) (n + 1) n
  have hf : S.f = 0 :=
    (standardSphereSucc_normalizedChains_aboveTop_isZero n).eq_of_src _ _
  K.homologyIsoSc' (n + 2) (n + 1) n (by simp) (by simp) ≪≫
    (S.asIsoHomologyπ hf).symm ≪≫ S.cyclesIsoKernel

/-- 正维标准单纯球面的归一化有理系数最高维同调群是
一维的。 -/
def standardSphereSuccNormalizedHomologyTopIsoRat (n : ℕ) :
    (standardSphereSuccNormalizedRationalChains n).homology (n + 1) ≅
      ModuleCat.of ℚ ℚ :=
  standardSphereSuccNormalizedHomologyTopIsoTopCycles n ≪≫
    standardSphereSuccTopCyclesIsoRat n

/-- 标准 `(n + 2)` 维单纯形的边界的
`n + 1` 次有理系数单纯同调群是一维的。 -/
def standardSphereSuccSimplicialHomologyTopIsoRat (n : ℕ) :
    ((∂Δ[n + 2] : SSet.{0}).chainComplex (ModuleCat.of ℚ ℚ)).homology (n + 1) ≅
      ModuleCat.of ℚ ℚ :=
  isoOfQuasiIsoAt
      ((∂Δ[n + 2] : SSet.{0}).toNormalizedChainComplex (ModuleCat.of ℚ ℚ)) (n + 1) ≪≫
    standardSphereSuccNormalizedHomologyTopIsoRat n

end Singular
end

end

end OAI.AlgebraicTopology.LocalHomology.SphereSimplicial
