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
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Subdivision.AffineMesh

import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Subdivision.AffineRelativeMesh

namespace OAI.AlgebraicTopology.Singular.SubdivisionAffineSupport

/-!
本模块移植自 Paul Lezeau 在
`sphere-six-complex` 的拉取请求 #49 中的相应文件，遵循 Apache-2.0 许可证。

# 迭代仿射细分的支撑

本文件将仿射重心细分的置换展开与网径估计中由细分历史确定的
几何胞腔联系起来。若某次迭代所得的各个胞腔从属于给定覆盖，
就将该次迭代的结果提升到从属于该覆盖的奇异小链复形中。
-/

section

noncomputable section

open _root_.AlgebraicTopology _root_.CategoryTheory _root_.CategoryTheory.Limits Set Simplicial

section
section

/-- 将 `x` 限制到由某一细分历史确定的迭代仿射胞腔上所得的奇异单纯形。 -/
noncomputable def iteratedAffineCellSingularSimplex
    (X : TopCat.{0}) (n : ℕ)
    (x : (TopCat.toSSet.obj X).obj
      (Opposite.op (SimplexCategory.mk n)))
    (ancestry : List (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffineMesh.TopAffineFlag n)) :
    (TopCat.toSSet.obj X).obj
      (Opposite.op (SimplexCategory.mk n)) :=
  (X.toSSetObjEquiv _).symm
    ((X.toSSetObjEquiv _ x).comp (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffineMesh.iteratedAffineCellMap n ancestry))

@[simp]
theorem toSSetObjEquiv_iteratedAffineCellSingularSimplex_apply
    (X : TopCat.{0}) (n : ℕ)
    (x : (TopCat.toSSet.obj X).obj
      (Opposite.op (SimplexCategory.mk n)))
    (ancestry : List (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffineMesh.TopAffineFlag n))
    (w : Convexity.StdSimplex ℝ (Fin (n + 1))) :
    X.toSSetObjEquiv _
        (iteratedAffineCellSingularSimplex X n x ancestry) w =
      X.toSSetObjEquiv _ x (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffineMesh.iteratedAffineCellMap n ancestry w) := by
  rfl

@[simp]
theorem iteratedAffineCellSingularSimplex_nil
    (X : TopCat.{0}) (n : ℕ)
    (x : (TopCat.toSSet.obj X).obj
      (Opposite.op (SimplexCategory.mk n))) :
    iteratedAffineCellSingularSimplex X n x [] = x := by
  apply (X.toSSetObjEquiv _).injective
  rfl

/-- 在细分历史中加入最新的旗，等同于用该仿射旗限制
父胞腔。 -/
theorem iteratedAffineCellSingularSimplex_cons
    (X : TopCat.{0}) (n : ℕ)
    (x : (TopCat.toSSet.obj X).obj
      (Opposite.op (SimplexCategory.mk n)))
    (F : _root_.OAI.AlgebraicTopology.Singular.SubdivisionAffineMesh.TopAffineFlag n) (ancestry : List (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffineMesh.TopAffineFlag n)) :
    iteratedAffineCellSingularSimplex X n x (F :: ancestry) =
      (TopCat.toSSet.map
        (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.singularSimplexTopCatMap X n
          (iteratedAffineCellSingularSimplex X n x ancestry))).app _
        (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.affineFlagSingularSimplex n n F) := by
  apply (X.toSSetObjEquiv _).injective
  apply ContinuousMap.ext
  intro w
  rfl

/-- 再用一个旗限制由细分历史确定的父胞腔，相当于将这个旗添加到
细分历史的开头。 -/
theorem iteratedAffineCellSingularSimplex_singleton_parent
    (X : TopCat.{0}) (n : ℕ)
    (x : (TopCat.toSSet.obj X).obj
      (Opposite.op (SimplexCategory.mk n)))
    (F : _root_.OAI.AlgebraicTopology.Singular.SubdivisionAffineMesh.TopAffineFlag n) (ancestry : List (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffineMesh.TopAffineFlag n)) :
    iteratedAffineCellSingularSimplex X n
        (iteratedAffineCellSingularSimplex X n x ancestry) [F] =
      iteratedAffineCellSingularSimplex X n x (F :: ancestry) := by
  calc
    iteratedAffineCellSingularSimplex X n
        (iteratedAffineCellSingularSimplex X n x ancestry) [F] =
        (TopCat.toSSet.map
          (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.singularSimplexTopCatMap X n
            (iteratedAffineCellSingularSimplex X n x ancestry))).app _
          (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.affineFlagSingularSimplex n n F) := by
            rw [iteratedAffineCellSingularSimplex_cons,
              iteratedAffineCellSingularSimplex_nil]
    _ = iteratedAffineCellSingularSimplex X n x (F :: ancestry) :=
      (iteratedAffineCellSingularSimplex_cons X n x F ancestry).symm

/-- 对生成元作一次仿射细分，结果恰为对各置换对应的极大旗所取的
带符号和。 -/
theorem affineSubdivisionSingularSimplexChain_eq_permutation_sum
    (X : TopCat.{0}) (n : ℕ)
    (x : (TopCat.toSSet.obj X).obj
      (Opposite.op (SimplexCategory.mk n))) :
    _root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.affineSubdivisionSingularSimplexChain X n x =
      ∑ σ : Equiv.Perm (Fin (n + 1)),
        _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.permutationSignInteger σ •
          (TopCat.toSSet.obj X).ιChainComplex
            (iteratedAffineCellSingularSimplex X n x
              [_root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.permutationMaximalFlagSimplex σ]) := by
  rw [_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.affineSubdivisionSingularSimplexChain,
    _root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.affineSubdividedSimplexFundamentalChain,
    _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.subdividedSimplexFundamentalChain, Preadditive.sum_comp,
    Preadditive.sum_comp]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [Preadditive.zsmul_comp,
    _root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.affineFlagChainMap_f, _root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.iota_affineFlagChainComponent,
    SSet.ι_chainComplexMap_f]
  apply congrArg (fun f ↦ _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.permutationSignInteger σ • f)
  rw [iteratedAffineCellSingularSimplex_cons,
    iteratedAffineCellSingularSimplex_nil]

/-- 在深度为 `m` 的细分过程中，每一步都选取一个由置换确定的极大旗。 -/
abbrev AffinePermutationAncestry (n m : ℕ) :=
  Fin m → Equiv.Perm (Fin (n + 1))

/-- 由置换构成的细分历史所编码的仿射旗列表，最新的旗排在最前面。 -/
noncomputable def affinePermutationAncestryFlags
    (n m : ℕ) (a : AffinePermutationAncestry n m) :
    List (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffineMesh.TopAffineFlag n) :=
  List.ofFn fun i ↦ _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.permutationMaximalFlagSimplex (a i)

/-- 沿置换构成的细分历史得到的各个定向符号的乘积。 -/
noncomputable def affinePermutationAncestrySign
    (n m : ℕ) (a : AffinePermutationAncestry n m) : ℤ :=
  ∏ i, _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.permutationSignInteger (a i)

@[simp]
theorem affinePermutationAncestryFlags_zero
    (n : ℕ) (a : AffinePermutationAncestry n 0) :
    affinePermutationAncestryFlags n 0 a = [] := by
  simp [affinePermutationAncestryFlags]

@[simp]
theorem affinePermutationAncestrySign_zero
    (n : ℕ) (a : AffinePermutationAncestry n 0) :
    affinePermutationAncestrySign n 0 a = 1 := by
  simp [affinePermutationAncestrySign]

@[simp]
theorem affinePermutationAncestryFlags_cons
    (n m : ℕ) (σ : Equiv.Perm (Fin (n + 1)))
    (a : AffinePermutationAncestry n m) :
    affinePermutationAncestryFlags n (m + 1) (Fin.cons σ a) =
      _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.permutationMaximalFlagSimplex σ ::
        affinePermutationAncestryFlags n m a := by
  simp [affinePermutationAncestryFlags]

@[simp]
theorem affinePermutationAncestrySign_cons
    (n m : ℕ) (σ : Equiv.Perm (Fin (n + 1)))
    (a : AffinePermutationAncestry n m) :
    affinePermutationAncestrySign n (m + 1) (Fin.cons σ a) =
      _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.permutationSignInteger σ * affinePermutationAncestrySign n m a := by
  simp [affinePermutationAncestrySign, Fin.prod_univ_succ]

/-- 生成元经过 `m` 次仿射细分后的精确展开式。其各项恰为由
深度为 `m` 的仿射细分历史所确定的奇异单纯形。 -/
theorem iota_affineSingularSubdivisionIterate_eq_ancestry_sum
    (X : TopCat.{0}) (n : ℕ)
    (x : (TopCat.toSSet.obj X).obj
      (Opposite.op (SimplexCategory.mk n))) :
    ∀ m : ℕ,
      (TopCat.toSSet.obj X).ιChainComplex x ≫
          (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffineIteration.affineSingularSubdivisionIterate X m).f n =
        ∑ a : AffinePermutationAncestry n m,
          affinePermutationAncestrySign n m a •
            (TopCat.toSSet.obj X).ιChainComplex
              (iteratedAffineCellSingularSimplex X n x
                (affinePermutationAncestryFlags n m a)) := by
  intro m
  induction m with
  | zero =>
      classical
      simp only [_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffineIteration.affineSingularSubdivisionIterate_zero]
      rw [Fintype.sum_unique]
      simp
  | succ m ih =>
      classical
      rw [_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffineIteration.affineSingularSubdivisionIterate_succ]
      change ((TopCat.toSSet.obj X).ιChainComplex x ≫
          (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffineIteration.affineSingularSubdivisionIterate X m).f n) ≫
            (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.affineSingularSubdivisionChainMap X).f n = _
      rw [ih, Preadditive.sum_comp]
      simp only [Preadditive.zsmul_comp,
        _root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.affineSingularSubdivisionChainMap_f,
        _root_.OAI.AlgebraicTopology.Singular.SubdivisionAffine.iota_affineSingularSubdivisionComponent,
        affineSubdivisionSingularSimplexChain_eq_permutation_sum,
        Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm, ← Fintype.sum_prod_type']
      apply Fintype.sum_equiv
        (Fin.consEquiv (fun _ : Fin (m + 1) ↦
          Equiv.Perm (Fin (n + 1)))) _ _
      rintro ⟨σ, a⟩
      change (affinePermutationAncestrySign n m a *
          _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.permutationSignInteger σ) • _ =
        affinePermutationAncestrySign n (m + 1) (Fin.cons σ a) •
          (TopCat.toSSet.obj X).ιChainComplex
            (iteratedAffineCellSingularSimplex X n x
              (affinePermutationAncestryFlags n (m + 1) (Fin.cons σ a)))
      rw [affinePermutationAncestrySign_cons,
        affinePermutationAncestryFlags_cons, mul_comm,
        iteratedAffineCellSingularSimplex_singleton_parent]

section CoverSmall

variable {ι : Type} (X : TopCat.{0}) (U : ι → Set X)

/-- 若由细分历史确定的几何胞腔落在某个覆盖成员内，则它定义了一个
从属于该覆盖的奇异小单纯形。 -/
theorem iteratedAffineCellSingularSimplex_mem_coverSmall
    (n : ℕ)
    (x : (TopCat.toSSet.obj X).obj
      (Opposite.op (SimplexCategory.mk n)))
    (ancestry : List (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffineMesh.TopAffineFlag n))
    (hsmall : ∃ i, X.toSSetObjEquiv _ x ''
      Set.range (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffineMesh.iteratedAffineCellMap n ancestry) ⊆ U i) :
    iteratedAffineCellSingularSimplex X n x ancestry ∈
      (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex X U).obj
        (Opposite.op (SimplexCategory.mk n)) := by
  rw [_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.mem_coverSmallSingularSubcomplex_iff_exists_preimage]
  obtain ⟨i, hi⟩ := hsmall
  let f : C(Convexity.StdSimplex ℝ (Fin (n + 1)), U i) :=
    ⟨fun w ↦
      ⟨X.toSSetObjEquiv _ x (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffineMesh.iteratedAffineCellMap n ancestry w),
        hi ⟨_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffineMesh.iteratedAffineCellMap n ancestry w, ⟨w, rfl⟩, rfl⟩⟩,
      Continuous.subtype_mk
        ((X.toSSetObjEquiv _ x).continuous.comp
          (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffineMesh.iteratedAffineCellMap n ancestry).continuous) _⟩
  refine ⟨i, (TopCat.toSSetObjEquiv _ _).symm f, ?_⟩
  apply (X.toSSetObjEquiv _).injective
  apply ContinuousMap.ext
  intro w
  rfl

/-- 与从属于覆盖的细分胞腔对应的奇异小单纯形。 -/
noncomputable def coverSmallIteratedAffineCellSimplex
    (n : ℕ)
    (x : (TopCat.toSSet.obj X).obj
      (Opposite.op (SimplexCategory.mk n)))
    (ancestry : List (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffineMesh.TopAffineFlag n))
    (hsmall : ∃ i, X.toSSetObjEquiv _ x ''
      Set.range (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffineMesh.iteratedAffineCellMap n ancestry) ⊆ U i) :
    (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex X U : SSet).obj
      (Opposite.op (SimplexCategory.mk n)) :=
  ⟨iteratedAffineCellSingularSimplex X n x ancestry,
    iteratedAffineCellSingularSimplex_mem_coverSmall X U n x ancestry hsmall⟩

@[simp]
theorem coverSmallIteratedAffineCellSimplex_val
    (n : ℕ)
    (x : (TopCat.toSSet.obj X).obj
      (Opposite.op (SimplexCategory.mk n)))
    (ancestry : List (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffineMesh.TopAffineFlag n))
    (hsmall : ∃ i, X.toSSetObjEquiv _ x ''
      Set.range (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffineMesh.iteratedAffineCellMap n ancestry) ⊆ U i) :
    (coverSmallIteratedAffineCellSimplex X U n x ancestry hsmall).1 =
      iteratedAffineCellSingularSimplex X n x ancestry :=
  rfl

/-- 按细分历史作带符号展开，并逐个生成元将其提升到从属于覆盖的小链上。 -/
noncomputable def coverSmallAffineAncestryLiftChain
    (n m : ℕ)
    (x : (TopCat.toSSet.obj X).obj
      (Opposite.op (SimplexCategory.mk n)))
    (hsmall : ∀ a : AffinePermutationAncestry n m,
      ∃ i, X.toSSetObjEquiv _ x ''
        Set.range (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffineMesh.iteratedAffineCellMap n
          (affinePermutationAncestryFlags n m a)) ⊆ U i) :
    AddCommGrpCat.of ℤ ⟶
      (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.CoverSmallIntegralSingularChainComplex X U).X n :=
  ∑ a : AffinePermutationAncestry n m,
    affinePermutationAncestrySign n m a •
      (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex X U : SSet).ιChainComplex
        (coverSmallIteratedAffineCellSimplex X U n x
          (affinePermutationAncestryFlags n m a) (hsmall a))

/-- 提升后由细分历史确定的链被映到原生成元经仿射细分迭代
所得的链。 -/
theorem coverSmallAffineAncestryLiftChain_comp_inclusion
    (n m : ℕ)
    (x : (TopCat.toSSet.obj X).obj
      (Opposite.op (SimplexCategory.mk n)))
    (hsmall : ∀ a : AffinePermutationAncestry n m,
      ∃ i, X.toSSetObjEquiv _ x ''
        Set.range (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffineMesh.iteratedAffineCellMap n
          (affinePermutationAncestryFlags n m a)) ⊆ U i) :
    coverSmallAffineAncestryLiftChain X U n m x hsmall ≫
        (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallIntegralSingularChainInclusion X U).f n =
      (TopCat.toSSet.obj X).ιChainComplex x ≫
        (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffineIteration.affineSingularSubdivisionIterate X m).f n := by
  change coverSmallAffineAncestryLiftChain X U n m x hsmall ≫
      (SSet.chainComplexMap (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex X U).ι
        (AddCommGrpCat.of ℤ)).f n = _
  rw [coverSmallAffineAncestryLiftChain, Preadditive.sum_comp]
  simp_rw [Preadditive.zsmul_comp, SSet.ι_chainComplexMap_f]
  exact (iota_affineSingularSubdivisionIterate_eq_ancestry_sum X n x m).symm

/-- 若生成元的每个深度为 `m` 的细分历史所确定的胞腔都从属于覆盖，则细分所得的
链落在该次数上的小链包含映射的像中。 -/
theorem affineSingularSubdivisionIterate_generator_mem_range_of_ancestries
    (n m : ℕ)
    (x : (TopCat.toSSet.obj X).obj
      (Opposite.op (SimplexCategory.mk n)))
    (hsmall : ∀ a : AffinePermutationAncestry n m,
      ∃ i, X.toSSetObjEquiv _ x ''
        Set.range (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffineMesh.iteratedAffineCellMap n
          (affinePermutationAncestryFlags n m a)) ⊆ U i) :
    (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffineIteration.affineSingularSubdivisionIterate X m).f n
        ((TopCat.toSSet.obj X).ιChainComplex
          (R := AddCommGrpCat.of ℤ) x 1) ∈
      Set.range ((_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallIntegralSingularChainInclusion X U).f n) := by
  refine ⟨coverSmallAffineAncestryLiftChain X U n m x hsmall 1, ?_⟩
  exact ConcreteCategory.congr_hom
    (coverSmallAffineAncestryLiftChain_comp_inclusion X U n m x hsmall) 1

@[simp]
theorem length_affinePermutationAncestryFlags
    (n m : ℕ) (a : AffinePermutationAncestry n m) :
    (affinePermutationAncestryFlags n m a).length = m := by
  simp [affinePermutationAncestryFlags]

/-- 一旦某次迭代的结果落在小链包含映射的像中，以后每次迭代的结果
也都落在该像中。 -/
theorem affineSingularSubdivisionIterate_mem_range_add
    (n m r : ℕ)
    (c : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.IntegralSingularChainComplexObj X).X n)
    (h : (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffineIteration.affineSingularSubdivisionIterate X m).f n c ∈
      Set.range ((_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallIntegralSingularChainInclusion X U).f n)) :
    (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffineIteration.affineSingularSubdivisionIterate X (m + r)).f n c ∈
      Set.range ((_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallIntegralSingularChainInclusion X U).f n) := by
  obtain ⟨y, hy⟩ := h
  refine ⟨(_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffineIteration.coverSmallAffineSubdivisionIterate X U r).f n y, ?_⟩
  have hcomm := ConcreteCategory.congr_hom
    (congrArg (fun f ↦ f.f n)
      (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffineIteration.coverSmallAffineSubdivisionIterate_comp_inclusion X U r)) y
  have hmiddle :
      (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffineIteration.affineSingularSubdivisionIterate X r).f n
          ((_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallIntegralSingularChainInclusion X U).f n y) =
        (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffineIteration.affineSingularSubdivisionIterate X r).f n
          ((_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffineIteration.affineSingularSubdivisionIterate X m).f n c) :=
    congrArg ((_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffineIteration.affineSingularSubdivisionIterate X r).f n) hy
  have htotal :
      (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffineIteration.affineSingularSubdivisionIterate X r).f n
          ((_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffineIteration.affineSingularSubdivisionIterate X m).f n c) =
        (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffineIteration.affineSingularSubdivisionIterate X (m + r)).f n c := by
    rw [_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffineMesh.affineSingularSubdivisionIterate_add]
    rfl
  exact hcomm.trans (hmiddle.trans htotal)

/-- 经若干次仿射细分后成为从属于覆盖的小链的所有链
构成加法子群，其中细分次数可依赖于链。 -/
noncomputable def affineSubdivisionEventuallySmallAddSubgroup
    (n : ℕ) : AddSubgroup ((_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.IntegralSingularChainComplexObj X).X n) where
  carrier := {c | ∃ m : ℕ,
    (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffineIteration.affineSingularSubdivisionIterate X m).f n c ∈
      Set.range ((_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallIntegralSingularChainInclusion X U).f n)}
  zero_mem' :=
    ⟨0, 0, ((_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallIntegralSingularChainInclusion X U).f n).hom.map_zero.trans
      ((_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffineIteration.affineSingularSubdivisionIterate X 0).f n).hom.map_zero.symm⟩
  add_mem' := by
    rintro c d ⟨m, hm⟩ ⟨r, hr⟩
    have hm' := affineSingularSubdivisionIterate_mem_range_add
      X U n m r c hm
    have hr' := affineSingularSubdivisionIterate_mem_range_add
      X U n r m d hr
    rw [Nat.add_comm r m] at hr'
    obtain ⟨yc, hyc⟩ := hm'
    obtain ⟨yd, hyd⟩ := hr'
    refine ⟨m + r, yc + yd, ?_⟩
    simp only [map_add]
    rw [hyc, hyd]
    exact ((_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffineIteration.affineSingularSubdivisionIterate X (m + r)).f n).hom.map_add c d |>.symm
  neg_mem' := by
    rintro c ⟨m, hm⟩
    obtain ⟨y, hy⟩ := hm
    refine ⟨m, -y, ?_⟩
    simp only [map_neg]
    rw [hy]
    exact ((_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffineIteration.affineSingularSubdivisionIterate X m).f n).hom.map_neg c |>.symm

/-- 只需对每个生成元验证置换所确定的细分历史满足从属性，就足以处理每条链，
所需的细分深度可以依赖于链。 -/
theorem exists_affineSubdivisionIterate_mem_range_of_generator_ancestries
    (n : ℕ)
    (hsmall : ∀ x : (TopCat.toSSet.obj X).obj
        (Opposite.op (SimplexCategory.mk n)),
      ∃ m : ℕ, ∀ a : AffinePermutationAncestry n m,
        ∃ i, X.toSSetObjEquiv _ x ''
          Set.range (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffineMesh.iteratedAffineCellMap n
            (affinePermutationAncestryFlags n m a)) ⊆ U i) :
    ∀ c : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.IntegralSingularChainComplexObj X).X n,
      ∃ m : ℕ, (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffineIteration.affineSingularSubdivisionIterate X m).f n c ∈
        Set.range ((_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallIntegralSingularChainInclusion X U).f n) := by
  let P := affineSubdivisionEventuallySmallAddSubgroup X U n
  let Q := AddCommGrpCat.of ((_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.IntegralSingularChainComplexObj X).X n ⧸ P)
  let q : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.IntegralSingularChainComplexObj X).X n ⟶ Q :=
    AddCommGrpCat.ofHom (QuotientAddGroup.mk' P)
  have hq : q = 0 := by
    apply (TopCat.toSSet.obj X).chainComplex_hom_ext
    intro x
    let j : AddCommGrpCat.of ℤ ⟶ (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.IntegralSingularChainComplexObj X).X n :=
      (TopCat.toSSet.obj X).ιChainComplex x
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro z
    change QuotientAddGroup.mk' P (j z) = 0
    obtain ⟨m, hm⟩ := hsmall x
    have hgen : j 1 ∈ P :=
      ⟨m, affineSingularSubdivisionIterate_generator_mem_range_of_ancestries
        X U n m x hm⟩
    have hzsmul := P.zsmul_mem hgen z
    have heq : j z = z • j 1 := by
      calc
        j z = j (z • (1 : ℤ)) := by simp
        _ = z • j 1 := j.hom.map_zsmul z 1
    rw [← heq] at hzsmul
    show j z ∈ (QuotientAddGroup.mk' P).ker
    rwa [QuotientAddGroup.ker_mk']
  intro c
  have hc : QuotientAddGroup.mk' P c = 0 := ConcreteCategory.congr_hom hq c
  change c ∈ P
  have hcker : c ∈ (QuotientAddGroup.mk' P).ker := hc
  rwa [QuotientAddGroup.ker_mk'] at hcker

/-- 若对每个奇异单纯形，都存在一个深度使该深度的所有细分胞腔都从属于覆盖，
则该次数的每条链都可经某次细分迭代变为从属于覆盖的小链。 -/
theorem exists_affineSubdivisionIterate_mem_range_of_ancestries
    (n : ℕ)
    (hsmall : ∀ x : (TopCat.toSSet.obj X).obj
        (Opposite.op (SimplexCategory.mk n)),
      ∃ m : ℕ, ∀ ancestry : List (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffineMesh.TopAffineFlag n),
        ancestry.length = m →
          ∃ i, X.toSSetObjEquiv _ x ''
            Set.range (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffineMesh.iteratedAffineCellMap n ancestry) ⊆ U i) :
    ∀ c : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.IntegralSingularChainComplexObj X).X n,
      ∃ m : ℕ, (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffineIteration.affineSingularSubdivisionIterate X m).f n c ∈
        Set.range ((_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallIntegralSingularChainInclusion X U).f n) := by
  apply exists_affineSubdivisionIterate_mem_range_of_generator_ancestries X U n
  intro x
  obtain ⟨m, hm⟩ := hsmall x
  exact ⟨m, fun a ↦ hm (affinePermutationAncestryFlags n m a)
    (length_affinePermutationAncestryFlags n m a)⟩

/-- 若深度为 `m` 的每个细分胞腔均从属于覆盖（深度可依赖于原来的
单纯形和次数），则每条奇异链经充分多次仿射细分后都会成为小链。 -/
theorem coverSmallAffineSubdivisionEventuallySmall_of_ancestries
    (hsmall : ∀ (n : ℕ) (x : (TopCat.toSSet.obj X).obj
        (Opposite.op (SimplexCategory.mk n))),
      ∃ m : ℕ, ∀ ancestry : List (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffineMesh.TopAffineFlag n),
        ancestry.length = m →
          ∃ i, X.toSSetObjEquiv _ x ''
            Set.range (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffineMesh.iteratedAffineCellMap n ancestry) ⊆ U i) :
    ∀ (n : ℕ) (x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.IntegralSingularChainComplexObj X).X n),
      ∃ (m : ℕ) (y : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.CoverSmallIntegralSingularChainComplex X U).X n),
        (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallIntegralSingularChainInclusion X U).f n y =
          (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffineIteration.affineSingularSubdivisionIterate X m).f n x := by
  apply _root_.OAI.AlgebraicTopology.Singular.SubdivisionAffineMesh.coverSmallAffineSubdivisionEventuallySmall_of_iterate_mem_range X U
  intro n c
  exact exists_affineSubdivisionIterate_mem_range_of_ancestries
    X U n (hsmall n) c

set_option linter.unnecessarySimpa false in
/-- 零维奇异单纯形本就从属于任意覆盖族。 -/
theorem exists_zero_dimensional_ancestry_depth_subordinate
    (hUcover : ⋃ i, U i = Set.univ)
    (x : (TopCat.toSSet.obj X).obj
      (Opposite.op (SimplexCategory.mk 0))) :
    ∃ m : ℕ, ∀ ancestry : List (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffineMesh.TopAffineFlag 0),
      ancestry.length = m →
        ∃ i, X.toSSetObjEquiv _ x ''
          Set.range (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffineMesh.iteratedAffineCellMap 0 ancestry) ⊆ U i := by
  refine ⟨0, fun ancestry hlength ↦ ?_⟩
  cases ancestry with
  | cons F ancestry => simp at hlength
  | nil =>
  let w₀ : Convexity.StdSimplex ℝ (Fin (0 + 1)) := Classical.arbitrary _
  have hwcover : X.toSSetObjEquiv _ x w₀ ∈ ⋃ i, U i := by
    rw [hUcover]
    trivial
  simp only [Set.mem_iUnion] at hwcover
  obtain ⟨i, hi⟩ := hwcover
  refine ⟨i, ?_⟩
  rintro y ⟨z, ⟨w, rfl⟩, rfl⟩
  have hw : w = w₀ := by
    apply (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin 1)).injective
    funext j
    have hj : j = 0 := Fin.eq_zero j
    subst j
    have h1 : w.weights 0 = 1 :=
      (Fin.sum_univ_one w.weights).symm.trans w.total_of_fintype
    have h2 : w₀.weights 0 = 1 :=
      (Fin.sum_univ_one w₀.weights).symm.trans w₀.total_of_fintype
    exact h1.trans h2.symm
  simpa [hw] using hi

/-- 任意有限奇异链经过充分多次仿射重心细分后，都会从属于给定的开覆盖。
在正次数上，结论来自相对网径的收缩性，
而在零次，奇异链本就足够小。 -/
theorem coverSmallAffineSubdivisionEventuallySmall_of_openCover
    (hUopen : ∀ i, IsOpen (U i)) (hUcover : ⋃ i, U i = Set.univ) :
    ∀ (n : ℕ) (x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.IntegralSingularChainComplexObj X).X n),
      ∃ (m : ℕ) (y : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.CoverSmallIntegralSingularChainComplex X U).X n),
        (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallIntegralSingularChainInclusion X U).f n y =
          (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffineIteration.affineSingularSubdivisionIterate X m).f n x := by
  apply coverSmallAffineSubdivisionEventuallySmall_of_ancestries X U
  intro n x
  cases n with
  | zero =>
      exact exists_zero_dimensional_ancestry_depth_subordinate X U hUcover x
  | succ n =>
      exact _root_.OAI.AlgebraicTopology.Singular.SubdivisionAffineRelativeMesh.exists_iteratedAffineCell_depth_subordinate X U hUopen hUcover
        (n + 1) (Nat.succ_le_succ (Nat.zero_le n)) x

end CoverSmall

end
end

end
end

end OAI.AlgebraicTopology.Singular.SubdivisionAffineSupport
