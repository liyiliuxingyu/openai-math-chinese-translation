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
import HodgeConjecture.Mathlib.Geometry.Convex.StdSimplexMetric

import HodgeConjecture.Lemmas.AlgebraicTopology.LocalHomology.Euclidean
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Excision.Field
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.SubsetChains
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.StandardSimplexCone
import HodgeConjecture.Lemmas.AlgebraicTopology.LocalHomology.SphereAffineBoundary
import Mathlib.Topology.Homotopy.Contractible

import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Subdivision.AffinePrism
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Contractible
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.Bound
import Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy

namespace OAI.AlgebraicTopology.LocalHomology.PuncturedEuclidean

open scoped OAI.Geometry.Foundations.ConvexStdSimplexMetric.Convexity.StdSimplex

open _root_.AlgebraicTopology

/-!
# 去心欧氏空间中的仿射球面类

无环填充的递归构造改编自 Paul Lezeau 在 `sphere-six-complex` 中的
`SphereSixComplex/Topology/SingularAffineSubdivisionPrism.lean`，对应提交为
`4a00b63d81550972eb77cecb0eff28ef142e40a0`。

仿射边界映射将显式给出的单纯基本循环映到构造标准欧氏局部类
所用的带定向边界循环。利用去心欧氏空间的有限开面覆盖，
可构造一个与各面相容且指向标准单纯球面的载体。
借助无环载体的棱柱构造和有理系数小链等价，这些映射给出
链同伦等价。因此，仿射边界映射在同调上诱导同构，
显式给出的去心空间中的类及正偶数维局部类分别生成相应的同调群。
-/

noncomputable section

open scoped _root_.OAI.Geometry.Foundations.ConvexStdSimplexMetric.Convexity.StdSimplex

open _root_.CategoryTheory _root_.CategoryTheory.Limits PartialOrder
open scoped Simplicial

section
namespace Singular

/-- 将最后一个顶点对应的仿射重心坐标归一化为零，
其余坐标即为 `ℝ^d` 上的通常坐标。下文只用到这些坐标之间的
大小关系，因而这种整体平移的归一化是典范的。 -/
def standardExtendedCoordinate (d : ℕ) (i : Fin (d + 1))
    (x : Fin d → ℝ) : ℝ :=
  Fin.lastCases 0 x i

@[simp]
lemma standardExtendedCoordinate_castSucc (d : ℕ) (i : Fin d)
    (x : Fin d → ℝ) :
    standardExtendedCoordinate d (Fin.castSucc i) x = x i := by
  simp [standardExtendedCoordinate]

@[simp]
lemma standardExtendedCoordinate_last (d : ℕ) (x : Fin d → ℝ) :
    standardExtendedCoordinate d (Fin.last d) x = 0 := by
  simp [standardExtendedCoordinate]

lemma standardExtendedCoordinate_standardAffineSimplex
    (d : ℕ) (i : Fin (d + 1)) (t : Convexity.StdSimplex ℝ (Fin (d + 1))) :
    standardExtendedCoordinate d i (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.standardAffineSimplex d t) =
      t i - t (Fin.last d) := by
  cases i using Fin.lastCases with
  | last => simp
  | cast i => simp [_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.standardAffineSimplex]

lemma stdSimplex_exists_pos {m : ℕ} (t : Convexity.StdSimplex ℝ (Fin (m + 1))) :
    ∃ i, 0 < t i := by
  have hsum : (∑ i, (t : Fin (m + 1) → ℝ) i) ≠ 0 :=
    t.total_of_fintype.symm ▸ one_ne_zero
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  exact ⟨i, lt_of_le_of_ne (t.weights_nonneg i) hi.symm⟩

lemma continuous_standardExtendedCoordinate (d : ℕ) (i : Fin (d + 1)) :
    Continuous (fun x : (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd ↦
      standardExtendedCoordinate d i x.1) := by
  change Continuous (fun x : ({0}ᶜ : Set (Fin d → ℝ)) ↦
    standardExtendedCoordinate d i x.1)
  cases i using Fin.lastCases with
  | last => simpa [standardExtendedCoordinate] using
      (continuous_const : Continuous (fun _ : ({0}ᶜ : Set (Fin d → ℝ)) ↦ (0 : ℝ)))
  | cast i =>
      convert (continuous_apply i).comp continuous_subtype_val using 1
      funext x
      exact standardExtendedCoordinate_castSucc d i x.1

/-- 有限面覆盖的第 `i` 个成员由第 `i` 个扩展坐标
未取最大值的点组成。 -/
def standardPuncturedFacetCover (d : ℕ) (i : Fin (d + 1)) :
    Set ((_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd) :=
  {x | ∃ j : Fin (d + 1),
    standardExtendedCoordinate d i x.1 < standardExtendedCoordinate d j x.1}

lemma isOpen_standardPuncturedFacetCover (d : ℕ) (i : Fin (d + 1)) :
    IsOpen (standardPuncturedFacetCover d i) := by
  rw [show standardPuncturedFacetCover d i =
      ⋃ j : Fin (d + 1), {x | standardExtendedCoordinate d i x.1 <
        standardExtendedCoordinate d j x.1} by
        ext
        simp [standardPuncturedFacetCover]]
  exact isOpen_iUnion fun j ↦ isOpen_lt
    (continuous_standardExtendedCoordinate d i)
    (continuous_standardExtendedCoordinate d j)

/-- 各个坐标未取最大值的点集覆盖去心坐标空间。 -/
lemma iUnion_standardPuncturedFacetCover (d : ℕ) :
    ⋃ i, standardPuncturedFacetCover d i = Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ ?_
  have hx : x.1 ≠ 0 := x.2
  obtain ⟨j, hj⟩ : ∃ j : Fin d, x.1 j ≠ 0 := by
    by_contra h
    simp only [not_exists, not_ne_iff] at h
    exact hx (funext h)
  rcases lt_or_gt_of_ne hj with hjneg | hjpos
  · exact Set.mem_iUnion.mpr ⟨Fin.castSucc j, Fin.last d, by simpa using hjneg⟩
  · exact Set.mem_iUnion.mpr ⟨Fin.last d, Fin.castSucc j, by simpa using hjpos⟩

/-- 没有点同时属于面覆盖的所有成员。 -/
lemma not_forall_mem_standardPuncturedFacetCover (d : ℕ)
    (x : (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd) :
    ¬ ∀ i, x ∈ standardPuncturedFacetCover d i := by
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ
    (fun i : Fin (d + 1) ↦ standardExtendedCoordinate d i x.1)
    Finset.univ_nonempty
  intro h
  obtain ⟨j, hj⟩ := h i
  exact (not_lt_of_ge (hi j (Finset.mem_univ j))) hj

/-- 该向量的扩展坐标在 `I` 上为 `-1`，在 `I` 之外为 `0`，然后将它们
整体平移，使最后一个扩展坐标为零。 -/
def standardFacetIntersectionCenter (d : ℕ) (I : Finset (Fin (d + 1))) :
    (Fin d → ℝ) :=
  fun j ↦ (if Fin.castSucc j ∈ I then (-1 : ℝ) else 0) -
    (if Fin.last d ∈ I then (-1 : ℝ) else 0)

lemma standardExtendedCoordinate_intersectionCenter (d : ℕ)
    (I : Finset (Fin (d + 1))) (i : Fin (d + 1)) :
    standardExtendedCoordinate d i (standardFacetIntersectionCenter d I) =
      (if i ∈ I then (-1 : ℝ) else 0) -
        (if Fin.last d ∈ I then (-1 : ℝ) else 0) := by
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [standardExtendedCoordinate]
  · simp [standardExtendedCoordinate, standardFacetIntersectionCenter]

lemma standardExtendedCoordinate_add_smul (d : ℕ) (i : Fin (d + 1))
    (a b : ℝ) (x y : Fin d → ℝ) :
    standardExtendedCoordinate d i (a • x + b • y) =
      a * standardExtendedCoordinate d i x +
        b * standardExtendedCoordinate d i y := by
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [standardExtendedCoordinate]
  · simp [standardExtendedCoordinate]

/-- 在环境坐标向量空间中表示的、满足有限多个面覆盖条件的
点集之交。 -/
def standardPuncturedFacetIntersectionSet (d : ℕ)
    (I : Finset (Fin (d + 1))) : Set (Fin d → ℝ) :=
  {x | ∀ i ∈ I, ∃ j : Fin (d + 1),
    standardExtendedCoordinate d i x < standardExtendedCoordinate d j x}

lemma standardFacetIntersectionCenter_mem (d : ℕ)
    (I : Finset (Fin (d + 1))) (hI : I ≠ Finset.univ) :
    standardFacetIntersectionCenter d I ∈
      standardPuncturedFacetIntersectionSet d I := by
  obtain ⟨j, hj⟩ : Iᶜ.Nonempty :=
    Finset.nonempty_iff_ne_empty.2 fun hc ↦ hI ((Finset.compl_eq_empty_iff I).1 hc)
  intro i hi
  refine ⟨j, ?_⟩
  rw [standardExtendedCoordinate_intersectionCenter,
    standardExtendedCoordinate_intersectionCenter]
  simp only [Finset.mem_compl] at hj
  by_cases hl : Fin.last d ∈ I <;> simp [hi, hj, hl]

lemma standardPuncturedFacetIntersectionSet_starConvex (d : ℕ)
    (I : Finset (Fin (d + 1))) (hI : I ≠ Finset.univ) :
    StarConvex ℝ (standardFacetIntersectionCenter d I)
      (standardPuncturedFacetIntersectionSet d I) := by
  rw [starConvex_iff_segment_subset]
  intro y hy z hz
  rw [segment_eq_image] at hz
  obtain ⟨b, hb, rfl⟩ := hz
  intro i hi
  by_cases hb0 : b = 0
  · subst b
    simpa using standardFacetIntersectionCenter_mem d I hI i hi
  · obtain ⟨j, hj⟩ := hy i hi
    refine ⟨j, ?_⟩
    rw [standardExtendedCoordinate_add_smul,
      standardExtendedCoordinate_add_smul]
    have hcenter : standardExtendedCoordinate d i
        (standardFacetIntersectionCenter d I) ≤
        standardExtendedCoordinate d j
          (standardFacetIntersectionCenter d I) := by
      rw [standardExtendedCoordinate_intersectionCenter,
        standardExtendedCoordinate_intersectionCenter]
      by_cases hjI : j ∈ I <;> simp [hi, hjI]
    have hbpos : 0 < b := lt_of_le_of_ne hb.1 (Ne.symm hb0)
    have ha : 0 ≤ 1 - b := sub_nonneg.mpr hb.2
    nlinarith

lemma standardPuncturedFacetIntersectionSet_ne_zero (d : ℕ)
    (I : Finset (Fin (d + 1))) (hI : I.Nonempty)
    {x : Fin d → ℝ}
    (hx : x ∈ standardPuncturedFacetIntersectionSet d I) : x ≠ 0 := by
  obtain ⟨i, hi⟩ := hI
  obtain ⟨j, hj⟩ := hx i hi
  rintro rfl
  have hzeroCoord (k : Fin (d + 1)) :
      standardExtendedCoordinate d k (0 : Fin d → ℝ) = 0 := by
    refine Fin.lastCases ?_ (fun l ↦ ?_) k <;> simp [standardExtendedCoordinate]
  rw [hzeroCoord i, hzeroCoord j] at hj
  exact (lt_self_iff_false 0).mp hj

/-- 面覆盖中任意真子族的交都可缩。 -/
lemma standardPuncturedFacetIntersection_contractibleSpace (d : ℕ)
    (I : Finset (Fin (d + 1))) (hI : I ≠ Finset.univ) :
    ContractibleSpace (standardPuncturedFacetIntersectionSet d I) :=
  (standardPuncturedFacetIntersectionSet_starConvex d I hI).contractibleSpace
    ⟨standardFacetIntersectionCenter d I,
      standardFacetIntersectionCenter_mem d I hI⟩

/-- 将上述面覆盖成员的同一交集表示为去心坐标空间的子空间。 -/
def standardPuncturedFacetIntersectionSubspace (d : ℕ)
    (I : Finset (Fin (d + 1))) : Set ((_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd) :=
  {x | x.1 ∈ standardPuncturedFacetIntersectionSet d I}

/-- 非空的面覆盖成员交在环境空间中和在嵌套子空间中的两种表示
彼此同胚。 -/
def standardPuncturedFacetIntersectionHomeomorph (d : ℕ)
    (I : Finset (Fin (d + 1))) (hI : I.Nonempty) :
    standardPuncturedFacetIntersectionSet d I ≃ₜ
      standardPuncturedFacetIntersectionSubspace d I where
  toFun x := ⟨⟨x.1,
    standardPuncturedFacetIntersectionSet_ne_zero d I hI x.2⟩, x.2⟩
  invFun x := ⟨x.1.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- 面覆盖的非空真子族之交在嵌套子空间的表示下可缩。 -/
lemma standardPuncturedFacetIntersectionSubspace_contractibleSpace (d : ℕ)
    (I : Finset (Fin (d + 1))) (hI : I.Nonempty) (hproper : I ≠ Finset.univ) :
    ContractibleSpace (standardPuncturedFacetIntersectionSubspace d I) := by
  let : ContractibleSpace (standardPuncturedFacetIntersectionSet d I) :=
    standardPuncturedFacetIntersection_contractibleSpace d I hproper
  exact (standardPuncturedFacetIntersectionHomeomorph d I hI).symm.contractibleSpace

/-- 面覆盖各子族之交之间的包含映射，关于子族的指标集反变。 -/
def standardPuncturedFacetIntersectionMapOfSubset (d : ℕ)
    {I J : Finset (Fin (d + 1))} (hIJ : I ⊆ J) :
    TopCat.of (standardPuncturedFacetIntersectionSubspace d J) ⟶
      TopCat.of (standardPuncturedFacetIntersectionSubspace d I) :=
  TopCat.ofHom
    ⟨fun x ↦ ⟨x.1, fun i hi ↦ x.2 i (hIJ hi)⟩,
      Continuous.subtype_mk continuous_subtype_val _⟩

@[reassoc (attr := simp)]
lemma standardPuncturedFacetIntersectionMapOfSubset_comp_inclusion
    (d : ℕ) {I J : Finset (Fin (d + 1))} (hIJ : I ⊆ J) :
    standardPuncturedFacetIntersectionMapOfSubset d hIJ ≫
        _root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.topologicalSubsetInclusion (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd
          (standardPuncturedFacetIntersectionSubspace d I) =
      _root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.topologicalSubsetInclusion (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd
        (standardPuncturedFacetIntersectionSubspace d J) := rfl

/-- 面覆盖的非空真子族之交的正次数整数系数奇异同调
为零。 -/
lemma standardPuncturedFacetIntersection_integralHomology_isZero
    (d k : ℕ) (I : Finset (Fin (d + 1)))
    (hI : I.Nonempty) (hproper : I ≠ Finset.univ) (hk : k ≠ 0) :
    IsZero (((TopCat.toSSet.obj (TopCat.of
      (standardPuncturedFacetIntersectionSubspace d I))).chainComplex
        (AddCommGrpCat.of ℤ)).homology k) := by
  change IsZero (((singularHomologyFunctor AddCommGrpCat k).obj
    (AddCommGrpCat.of ℤ)).obj
      (TopCat.of (standardPuncturedFacetIntersectionSubspace d I)))
  let : ContractibleSpace (standardPuncturedFacetIntersectionSubspace d I) :=
    standardPuncturedFacetIntersectionSubspace_contractibleSpace d I hI hproper
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit
    (standardPuncturedFacetIntersectionSubspace d I)
  have hunit :=
    AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      AddCommGrpCat k (AddCommGrpCat.of ℤ) (TopCat.of Unit) hk
  let : Subsingleton (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffinePrism.IntegralSingularHomology k Unit) :=
    AddCommGrpCat.subsingleton_of_isZero hunit
  let he := _root_.OAI.AlgebraicTopology.Singular.SubdivisionAffinePrism.integralSingularHomologyEquivOfHomotopyEquiv k e
  let : Subsingleton
      (_root_.OAI.AlgebraicTopology.Singular.SubdivisionAffinePrism.IntegralSingularHomology k
        (standardPuncturedFacetIntersectionSubspace d I)) :=
    ⟨fun x y ↦ he.injective (Subsingleton.elim _ _)⟩
  exact AddCommGrpCat.isZero_of_subsingleton _

/-- 面覆盖的非空真子族之交的整数系数奇异链复形在正次数上
正合。 -/
lemma standardPuncturedFacetIntersection_integralExactAt
    (d k : ℕ) (I : Finset (Fin (d + 1)))
    (hI : I.Nonempty) (hproper : I ≠ Finset.univ) (hk : k ≠ 0) :
    ((TopCat.toSSet.obj (TopCat.of
      (standardPuncturedFacetIntersectionSubspace d I))).chainComplex
        (AddCommGrpCat.of ℤ)).ExactAt k := by
  let K := (TopCat.toSSet.obj (TopCat.of
    (standardPuncturedFacetIntersectionSubspace d I))).chainComplex
      (AddCommGrpCat.of ℤ)
  rw [K.exactAt_iff_isZero_homology]
  exact standardPuncturedFacetIntersection_integralHomology_isZero
    d k I hI hproper hk

/-- 面覆盖的非空真子族之交中的每个正次数整数系数循环
在该交集中都有填充链。 -/
lemma exists_standardPuncturedFacetIntersection_integralCycleFiller
    (d n : ℕ) (I : Finset (Fin (d + 1)))
    (hI : I.Nonempty) (hproper : I ≠ Finset.univ)
    (z : AddCommGrpCat.of ℤ ⟶
      ((TopCat.toSSet.obj (TopCat.of
        (standardPuncturedFacetIntersectionSubspace d I))).chainComplex
          (AddCommGrpCat.of ℤ)).X (n + 1))
    (hz : z ≫
      ((TopCat.toSSet.obj (TopCat.of
        (standardPuncturedFacetIntersectionSubspace d I))).chainComplex
          (AddCommGrpCat.of ℤ)).d (n + 1) n = 0) :
    ∃ p : AddCommGrpCat.of ℤ ⟶
        ((TopCat.toSSet.obj (TopCat.of
          (standardPuncturedFacetIntersectionSubspace d I))).chainComplex
            (AddCommGrpCat.of ℤ)).X (n + 2),
      p ≫ ((TopCat.toSSet.obj (TopCat.of
        (standardPuncturedFacetIntersectionSubspace d I))).chainComplex
          (AddCommGrpCat.of ℤ)).d (n + 2) (n + 1) = z := by
  let K := (TopCat.toSSet.obj (TopCat.of
    (standardPuncturedFacetIntersectionSubspace d I))).chainComplex
      (AddCommGrpCat.of ℤ)
  have hexact : (K.sc' (n + 2) (n + 1) n).Exact :=
    (K.exactAt_iff' (i := n + 2) (j := n + 1) (k := n)
      (by simp) (by simp)).mp
        (standardPuncturedFacetIntersection_integralExactAt
          d (n + 1) I hI hproper (by lia))
  have hz1 : K.d (n + 1) n (z 1) = 0 := by
    simpa using ConcreteCategory.congr_hom hz 1
  obtain ⟨p, hp⟩ := (ShortComplex.ab_exact_iff _).mp hexact (z 1) hz1
  change K.X (n + 2) at p
  change K.d (n + 2) (n + 1) p = z 1 at hp
  refine ⟨AddCommGrpCat.asHom p, ?_⟩
  apply AddCommGrpCat.int_hom_ext
  change K.d (n + 2) (n + 1) ((AddCommGrpCat.asHom p) 1) = z 1
  rwa [AddCommGrpCat.asHom_hom_apply, one_zsmul]

/-- 若一个整数系数奇异零链在各连通分支上的增广均为零，则它是边界。 -/
lemma exists_integralSingularZeroChain_filler
    (X : TopCat.{0})
    (z : AddCommGrpCat.of ℤ ⟶
      ((TopCat.toSSet.obj X).chainComplex (AddCommGrpCat.of ℤ)).X 0)
    (hz : z ≫ SSet.π₀.fromChainComplexXZero
      (TopCat.toSSet.obj X) (AddCommGrpCat.of ℤ) = 0) :
    ∃ p : AddCommGrpCat.of ℤ ⟶
        ((TopCat.toSSet.obj X).chainComplex (AddCommGrpCat.of ℤ)).X 1,
      p ≫ ((TopCat.toSSet.obj X).chainComplex
        (AddCommGrpCat.of ℤ)).d 1 0 = z := by
  let K := (TopCat.toSSet.obj X).chainComplex (AddCommGrpCat.of ℤ)
  let q := SSet.π₀.fromChainComplexXZero
    (TopCat.toSSet.obj X) (AddCommGrpCat.of ℤ)
  let S : ShortComplex AddCommGrpCat :=
    ShortComplex.mk (K.d 1 0) q (SSet.π₀.d_fromChainComplexXZero
      (TopCat.toSSet.obj X) (AddCommGrpCat.of ℤ) 1)
  have hexact : S.Exact := ShortComplex.exact_of_g_is_cokernel S
    (SSet.isColimitCokernelCoforkChainComplexDOneZero
      (TopCat.toSSet.obj X) (AddCommGrpCat.of ℤ))
  have hz1 : q (z 1) = 0 := by
    simpa [q] using ConcreteCategory.congr_hom hz 1
  obtain ⟨p, hp⟩ := (S.ab_exact_iff).mp hexact (z 1) hz1
  change K.X 1 at p
  change K.d 1 0 p = z 1 at hp
  refine ⟨AddCommGrpCat.asHom p, ?_⟩
  apply AddCommGrpCat.int_hom_ext
  change K.d 1 0 ((AddCommGrpCat.asHom p) 1) = z 1
  rwa [AddCommGrpCat.asHom_hom_apply, one_zsmul]

open scoped Classical in
/-- 给定从属于覆盖的奇异单纯形，取使它能经相应覆盖成员分解的所有指标。 -/
def standardFacetCarrier (d : ℕ) {n : SimplexCategoryᵒᵖ}
    (x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet).obj n) :
    Finset (Fin (d + 1)) :=
  Finset.univ.filter fun i ↦ x.1 ∈
      (SSet.Subcomplex.range (TopCat.toSSet.map
        (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.topologicalSubsetInclusion (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd
          (standardPuncturedFacetCover d i)))).obj n

lemma standardFacetCarrier_nonempty (d : ℕ) {n : SimplexCategoryᵒᵖ}
    (x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet).obj n) :
    (standardFacetCarrier d x).Nonempty := by
  classical
  have hx := x.2
  rw [_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.mem_coverSmallSingularSubcomplex_iff] at hx
  obtain ⟨i, hi⟩ := hx
  refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

lemma standardFacetCarrier_ne_univ (d : ℕ) {n : SimplexCategoryᵒᵖ}
    (x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet).obj n) :
    standardFacetCarrier d x ≠ Finset.univ := by
  classical
  intro hall
  let t : Convexity.StdSimplex ℝ (Fin (n.unop.len + 1)) := Convexity.StdSimplex.barycenter
  let p : (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd :=
    ((_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd.toSSetObjEquiv n x.1) t
  apply not_forall_mem_standardPuncturedFacetCover d p
  intro i
  have hi : i ∈ standardFacetCarrier d x := by rw [hall]; simp
  rw [standardFacetCarrier, Finset.mem_filter] at hi
  exact (_root_.OAI.AlgebraicTopology.Singular.SubsetChains.singularSimplex_mem_range_subset
    (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d i) x.1).mp hi.2 ⟨t, rfl⟩

lemma standardFacetCarrier_mono_map (d : ℕ)
    {m n : SimplexCategory} (f : m ⟶ n)
    (x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet).obj
        (Opposite.op n)) :
    standardFacetCarrier d x ⊆
      standardFacetCarrier d
        ((_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
          (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet).map f.op x) := by
  classical
  intro i hi
  rw [standardFacetCarrier, Finset.mem_filter] at hi ⊢
  exact ⟨Finset.mem_univ i, (SSet.Subcomplex.range (TopCat.toSSet.map
    (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.topologicalSubsetInclusion (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd
      (standardPuncturedFacetCover d i)))).map f.op hi.2⟩

lemma standardFacetCarrier_mono_delta (d n : ℕ) (i : Fin (n + 2))
    (x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet) _⦋n + 1⦌) :
    standardFacetCarrier d x ⊆
      standardFacetCarrier d
        ((_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
          (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd
            (standardPuncturedFacetCover d) : SSet).δ i x) :=
  standardFacetCarrier_mono_map d (SimplexCategory.δ i) x

/-- 在每个单纯次数上，由 `x` 表示的奇异单纯形都落在
所有包含 `x` 的覆盖成员的交集中。 -/
lemma standardFacetCarrierSource_image_subset_intersection
    (d : ℕ) {n : ℕ}
    (x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet) _⦋n⦌)
    (q : SimplexCategoryᵒᵖ) (y : (Δ[n] : SSet.{0}).obj q) :
    Set.range ((_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd.toSSetObjEquiv q
      ((SSet.yonedaEquiv.symm x.1).app q y)) ⊆
      standardPuncturedFacetIntersectionSubspace d
        (standardFacetCarrier d x) := by
  classical
  rintro _ ⟨t, rfl⟩ i hi
  rw [standardFacetCarrier, Finset.mem_filter] at hi
  apply (_root_.OAI.AlgebraicTopology.Singular.SubsetChains.singularSimplex_mem_range_subset
    (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d i) x.1).mp hi.2
  let f : q.unop ⟶ SimplexCategory.mk n := SSet.stdSimplex.objEquiv y
  refine ⟨Convexity.StdSimplex.map f t, ?_⟩
  have hy : y = SSet.stdSimplex.objEquiv.symm f :=
    (SSet.stdSimplex.objEquiv.symm_apply_apply y).symm
  rw [hy, SSet.yonedaEquiv_symm_app_objEquiv_symm,
    TopCat.toSSetObjEquiv_naturality_apply]

/-- 将源奇异单纯形提升到其载体指定的
可缩交集中。 -/
def standardFacetCarrierSourceIntersectionMap
    (d : ℕ) {n : ℕ}
    (x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet) _⦋n⦌) :
    (Δ[n] : SSet.{0}) ⟶
      TopCat.toSSet.obj (TopCat.of
        (standardPuncturedFacetIntersectionSubspace d
          (standardFacetCarrier d x))) :=
  _root_.OAI.AlgebraicTopology.Singular.SubsetChains.singularSimplicialMapLiftToSubset _ (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd _
    (SSet.yonedaEquiv.symm x.1)
    (standardFacetCarrierSource_image_subset_intersection d x)

/-- 限制所指定的面覆盖成员的交集后，提升所得的源单纯形
与取面相容。 -/
lemma standardFacetCarrierSourceIntersectionMap_delta
    (d n : ℕ) (i : Fin (n + 2))
    (x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet) _⦋n + 1⦌) :
    standardFacetCarrierSourceIntersectionMap d
        ((_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
          (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet).δ i x) ≫
      TopCat.toSSet.map (standardPuncturedFacetIntersectionMapOfSubset d
        (standardFacetCarrier_mono_delta d n i x)) =
    SSet.stdSimplex.map (SimplexCategory.δ i) ≫
      standardFacetCarrierSourceIntersectionMap d x := by
  let hsub := standardFacetCarrier_mono_delta d n i x
  change standardFacetCarrier d x ⊆
    standardFacetCarrier d
      ((_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
        (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet).δ i x) at hsub
  change standardFacetCarrierSourceIntersectionMap d
        ((_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
          (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet).δ i x) ≫
      TopCat.toSSet.map (standardPuncturedFacetIntersectionMapOfSubset d hsub) = _
  apply _root_.OAI.AlgebraicTopology.Singular.SubsetChains.singularSimplicialMapToSubset_ext _ (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd
    (standardPuncturedFacetIntersectionSubspace d (standardFacetCarrier d x))
  calc
    _ = standardFacetCarrierSourceIntersectionMap d
          ((_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
            (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd
              (standardPuncturedFacetCover d) : SSet).δ i x) ≫
        TopCat.toSSet.map
          (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.topologicalSubsetInclusion (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd
            (standardPuncturedFacetIntersectionSubspace d
              (standardFacetCarrier d
                ((_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
                  (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd
                    (standardPuncturedFacetCover d) : SSet).δ i x)))) := by
          rw [Category.assoc, ← Functor.map_comp,
            standardPuncturedFacetIntersectionMapOfSubset_comp_inclusion]
    _ = SSet.yonedaEquiv.symm
          (((_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
            (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd
              (standardPuncturedFacetCover d) : SSet).δ i x).1) := by
          unfold standardFacetCarrierSourceIntersectionMap
          rw [_root_.OAI.AlgebraicTopology.Singular.SubsetChains.singularSimplicialMapLiftToSubset_comp_inclusion]
    _ = SSet.stdSimplex.map (SimplexCategory.δ i) ≫
          SSet.yonedaEquiv.symm x.1 :=
      (SSet.stdSimplex.δ_comp_yonedaEquiv_symm x.1 i).symm
    _ = _ := by
      unfold standardFacetCarrierSourceIntersectionMap
      rw [Category.assoc,
        _root_.OAI.AlgebraicTopology.Singular.SubsetChains.singularSimplicialMapLiftToSubset_comp_inclusion]

/-- 先作细分再取末顶点，沿提升后的源单纯形转移此复合映射。 -/
def standardFacetCarrierSourceSubdivisionIntersectionMap
    (d : ℕ) {n : ℕ}
    (x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet) _⦋n⦌) :
    SimplexCategory.sd.{0}.obj (SimplexCategory.mk n) ⟶
      TopCat.toSSet.obj (TopCat.of
        (standardPuncturedFacetIntersectionSubspace d
          (standardFacetCarrier d x))) :=
  _root_.OAI.AlgebraicTopology.Singular.SubdivisionBasic.simplexSubdivisionLastVertex.app (SimplexCategory.mk n) ≫
    standardFacetCarrierSourceIntersectionMap d x

/-- 对源单纯形先作细分再取末顶点所得映射的提升与取面相容。 -/
lemma standardFacetCarrierSourceSubdivisionIntersectionMap_delta
    (d n : ℕ) (i : Fin (n + 2))
    (x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet) _⦋n + 1⦌) :
    standardFacetCarrierSourceSubdivisionIntersectionMap d
        ((_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
          (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet).δ i x) ≫
      TopCat.toSSet.map (standardPuncturedFacetIntersectionMapOfSubset d
        (standardFacetCarrier_mono_delta d n i x)) =
    SimplexCategory.sd.{0}.map (SimplexCategory.δ i) ≫
      standardFacetCarrierSourceSubdivisionIntersectionMap d x := by
  unfold standardFacetCarrierSourceSubdivisionIntersectionMap
  rw [Category.assoc, standardFacetCarrierSourceIntersectionMap_delta, ← Category.assoc,
    ← _root_.OAI.AlgebraicTopology.Singular.SubdivisionBasic.simplexSubdivisionLastVertex.naturality, Category.assoc]

open scoped Classical in
/-- 相应覆盖成员包含 `A` 中所有顶点的像的那些覆盖指标。 -/
def standardFacetCarrierAtFace (d : ℕ) {n : ℕ}
    (x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet) _⦋n⦌)
    (A : NonemptyFiniteChains (ULift.{0} (Fin (n + 1)))) :
    Finset (Fin (d + 1)) :=
  Finset.univ.filter fun i ↦
    ∀ a ∈ A.finset,
      ((_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd.toSSetObjEquiv _ x.1)
        (Convexity.StdSimplex.single a.down) ∈
        standardPuncturedFacetCover d i

lemma standardFacetCarrierAtFace_nonempty (d : ℕ) {n : ℕ}
    (x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet) _⦋n⦌)
    (A : NonemptyFiniteChains (ULift.{0} (Fin (n + 1)))) :
    (standardFacetCarrierAtFace d x A).Nonempty := by
  classical
  obtain ⟨i, hi⟩ := standardFacetCarrier_nonempty d x
  rw [standardFacetCarrier, Finset.mem_filter] at hi
  refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun a _ ↦ ?_⟩⟩
  exact (_root_.OAI.AlgebraicTopology.Singular.SubsetChains.singularSimplex_mem_range_subset
    (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d i) x.1).mp hi.2
    ⟨Convexity.StdSimplex.single a.down, rfl⟩

lemma standardFacetCarrier_subset_atFace (d : ℕ) {n : ℕ}
    (x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet) _⦋n⦌)
    (A : NonemptyFiniteChains (ULift.{0} (Fin (n + 1)))) :
    standardFacetCarrier d x ⊆ standardFacetCarrierAtFace d x A := by
  classical
  intro i hi
  rw [standardFacetCarrier, Finset.mem_filter] at hi
  rw [standardFacetCarrierAtFace, Finset.mem_filter]
  refine ⟨Finset.mem_univ i, fun a _ ↦ ?_⟩
  exact (_root_.OAI.AlgebraicTopology.Singular.SubsetChains.singularSimplex_mem_range_subset
    (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d i) x.1).mp hi.2
    ⟨Convexity.StdSimplex.single a.down, rfl⟩

lemma standardFacetCarrierAtFace_ne_univ (d : ℕ) {n : ℕ}
    (x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet) _⦋n⦌)
    (A : NonemptyFiniteChains (ULift.{0} (Fin (n + 1)))) :
    standardFacetCarrierAtFace d x A ≠ Finset.univ := by
  classical
  intro hall
  obtain ⟨a, ha⟩ := A.nonempty
  let p : (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd :=
    ((_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd.toSSetObjEquiv _ x.1)
      (Convexity.StdSimplex.single a.down)
  apply not_forall_mem_standardPuncturedFacetCover d p
  intro i
  have hi : i ∈ standardFacetCarrierAtFace d x A := by rw [hall]; simp
  rw [standardFacetCarrierAtFace, Finset.mem_filter] at hi
  exact hi.2 a ha

lemma standardFacetCarrierAtFace_antitone (d : ℕ) {n : ℕ}
    (x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet) _⦋n⦌)
    {A B : NonemptyFiniteChains (ULift.{0} (Fin (n + 1)))} (hAB : A ≤ B) :
    standardFacetCarrierAtFace d x B ⊆ standardFacetCarrierAtFace d x A := by
  classical
  intro i hi
  rw [standardFacetCarrierAtFace, Finset.mem_filter] at hi ⊢
  exact ⟨Finset.mem_univ i, fun a ha ↦ hi.2 a (hAB ha)⟩

/-- 补载体是顶点集的非空真子集，并随面的扩大而扩大。 -/
def standardFacetComplementCarrier (d : ℕ) {n : ℕ}
    (x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet) _⦋n⦌)
    (A : NonemptyFiniteChains (ULift.{0} (Fin (n + 1)))) :
    Finset (Fin (d + 1)) :=
  (standardFacetCarrierAtFace d x A)ᶜ

lemma standardFacetComplementCarrier_nonempty (d : ℕ) {n : ℕ}
    (x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet) _⦋n⦌)
    (A : NonemptyFiniteChains (ULift.{0} (Fin (n + 1)))) :
    (standardFacetComplementCarrier d x A).Nonempty := by
  rw [standardFacetComplementCarrier, Finset.nonempty_iff_ne_empty,
    ne_eq, Finset.compl_eq_empty_iff]
  exact standardFacetCarrierAtFace_ne_univ d x A

lemma standardFacetComplementCarrier_mono (d : ℕ) {n : ℕ}
    (x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet) _⦋n⦌) :
    Monotone (standardFacetComplementCarrier d x) := by
  intro A B hAB
  exact Finset.compl_subset_compl.mpr
    (standardFacetCarrierAtFace_antitone d x hAB)

/-- 补载体中的最大顶点。 -/
def standardFacetComplementCarrierMax (d : ℕ) {n : ℕ}
    (x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet) _⦋n⦌)
    (A : NonemptyFiniteChains (ULift.{0} (Fin (n + 1)))) : Fin (d + 1) :=
  (standardFacetComplementCarrier d x A).max'
    (standardFacetComplementCarrier_nonempty d x A)

lemma standardFacetComplementCarrierMax_mono (d : ℕ) {n : ℕ}
    (x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet) _⦋n⦌) :
    Monotone (standardFacetComplementCarrierMax d x) := by
  intro A B hAB
  apply Finset.max'_le
  intro i hi
  exact Finset.le_max' _ i (standardFacetComplementCarrier_mono d x hAB hi)

/-- 面载体之外的最大顶点，随面的扩大而单调不减。 -/
def standardFacetCarrierVertexOrderHom (d : ℕ) {n : ℕ}
    (x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet) _⦋n⦌) :
    NonemptyFiniteChains (ULift.{0} (Fin (n + 1))) →o
      ULift.{0} (Fin (d + 1)) where
  toFun A := ULift.up (standardFacetComplementCarrierMax d x A)
  monotone' _ _ hAB := standardFacetComplementCarrierMax_mono d x hAB

/-- 从单纯形的细分到以覆盖指标为顶点的标准单纯形
的载体映射。 -/
def standardFacetCarrierSimplexMap (d : ℕ) {n : ℕ}
    (x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet) _⦋n⦌) :
    SimplexCategory.sd.{0}.obj (SimplexCategory.mk n) ⟶ (Δ[d] : SSet.{0}) :=
  nerveMap (standardFacetCarrierVertexOrderHom d x).monotone.functor ≫
    (SSet.stdSimplex.isoNerve d).inv

@[simp]
lemma standardFacetCarrierSimplexMap_objEquiv_apply (d : ℕ) {n k : ℕ}
    (x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet) _⦋n⦌)
    (F : (SimplexCategory.sd.{0}.obj (SimplexCategory.mk n)) _⦋k⦌)
    (r : Fin (k + 1)) :
    (SSet.stdSimplex.objEquiv
      ((standardFacetCarrierSimplexMap d x).app _ F)).toOrderHom r =
      ((standardFacetCarrierVertexOrderHom d x) (F.obj r)).down :=
  rfl

@[simp]
lemma standardFacetCarrierSimplexMap_apply (d : ℕ) {n k : ℕ}
    (x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet) _⦋n⦌)
    (F : (SimplexCategory.sd.{0}.obj (SimplexCategory.mk n)) _⦋k⦌)
    (r : Fin (k + 1)) :
    ((standardFacetCarrierSimplexMap d x).app _ F) r =
      standardFacetComplementCarrierMax d x (F.obj r) := rfl

lemma standardFacetComplementCarrierMax_mem (d : ℕ) {n : ℕ}
    (x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet) _⦋n⦌)
    (A : NonemptyFiniteChains (ULift.{0} (Fin (n + 1)))) :
    standardFacetComplementCarrierMax d x A ∈
      standardFacetComplementCarrier d x A :=
  Finset.max'_mem _ _

/-- 载体给出的每个单纯形都遗漏至少一个覆盖顶点，因而位于
单纯边界内。 -/
lemma standardFacetCarrierSimplexMap_mem_boundary (d : ℕ) {n k : ℕ}
    (x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet) _⦋n⦌)
    (F : (SimplexCategory.sd.{0}.obj (SimplexCategory.mk n)) _⦋k⦌) :
    (standardFacetCarrierSimplexMap d x).app _ F ∈ (∂Δ[d]).obj
      (Opposite.op (SimplexCategory.mk k)) := by
  rw [SSet.mem_boundary_iff_notMem_range]
  let A := F.obj (Fin.last k)
  obtain ⟨j, hj⟩ := standardFacetCarrierAtFace_nonempty d x A
  refine ⟨j, ?_⟩
  rintro ⟨r, hr⟩
  have hmaxmem := standardFacetComplementCarrierMax_mem d x (F.obj r)
  have hjface : j ∈ standardFacetComplementCarrier d x (F.obj r) := by
    rw [← hr]
    simpa only [standardFacetCarrierSimplexMap_apply] using hmaxmem
  have hjmax : j ∈ standardFacetComplementCarrier d x A :=
    standardFacetComplementCarrier_mono d x (F.monotone (Fin.le_last r)) hjface
  exact (Finset.mem_compl.mp hjmax) hj

/-- 将载体映射提升到以覆盖指标为顶点的单纯形的单纯边界。 -/
def standardFacetCarrierBoundarySimplexMap (d : ℕ) {n : ℕ}
    (x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet) _⦋n⦌) :
    SimplexCategory.sd.{0}.obj (SimplexCategory.mk n) ⟶ (∂Δ[d] : SSet.{0}) :=
  SSet.Subcomplex.lift (standardFacetCarrierSimplexMap d x) (by
    rintro q y ⟨F, rfl⟩
    exact standardFacetCarrierSimplexMap_mem_boundary d x F)

@[reassoc (attr := simp)]
lemma standardFacetCarrierBoundarySimplexMap_comp_inclusion (d : ℕ) {n : ℕ}
    (x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet) _⦋n⦌) :
    standardFacetCarrierBoundarySimplexMap d x ≫ (∂Δ[d]).ι =
      standardFacetCarrierSimplexMap d x := rfl

/-- 载体选出的每个顶点都避开所有包含原单纯形的
覆盖成员的指标。 -/
lemma standardFacetCarrierBoundarySimplexMap_avoids_carrier
    (d : ℕ) {n k : ℕ}
    (x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet) _⦋n⦌)
    (F : (SimplexCategory.sd.{0}.obj (SimplexCategory.mk n)).obj
      (Opposite.op (SimplexCategory.mk k)))
    (i : Fin (d + 1)) (hi : i ∈ standardFacetCarrier d x) :
    i ∉ Set.range
      ((standardFacetCarrierBoundarySimplexMap d x).app _ F).1 := by
  rintro ⟨r, hr⟩
  have himax := standardFacetComplementCarrierMax_mem d x (F.obj r)
  change standardFacetComplementCarrierMax d x (F.obj r) ∈
    (standardFacetCarrierAtFace d x (F.obj r))ᶜ at himax
  have hvalue := standardFacetCarrierSimplexMap_apply d x F r
  have hinclusion := congrArg
    (fun f : SimplexCategory.sd.{0}.obj (SimplexCategory.mk n) ⟶
      (Δ[d] : SSet.{0}) ↦ f.app _ F)
    (standardFacetCarrierBoundarySimplexMap_comp_inclusion d x)
  change ((standardFacetCarrierBoundarySimplexMap d x).app _ F).1 =
    (standardFacetCarrierSimplexMap d x).app _ F at hinclusion
  have heq : standardFacetComplementCarrierMax d x (F.obj r) = i :=
    hvalue.symm.trans hr
  apply Finset.mem_compl.mp himax
  rw [heq]
  exact standardFacetCarrier_subset_atFace d x (F.obj r) hi

/-- 余维一的面所对应的顶点单射。 -/
def standardFaceVertexOrderHom (n : ℕ) (i : Fin (n + 2)) :
    ULift.{0} (Fin (n + 1)) →o ULift.{0} (Fin (n + 2)) :=
  (SimplexCategory.toPartOrd.{0}.map (SimplexCategory.δ i)).hom

@[simp]
lemma standardFaceVertexOrderHom_apply (n : ℕ) (i : Fin (n + 2))
    (a : ULift.{0} (Fin (n + 1))) :
    standardFaceVertexOrderHom n i a = ULift.up (i.succAbove a.down) :=
  rfl

@[simp]
lemma coverSmallFacet_toSSetObjEquiv_delta_vertex (d n : ℕ) (i : Fin (n + 2))
    (x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet) _⦋n + 1⦌)
    (a : Fin (n + 1)) :
    ((_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd.toSSetObjEquiv _
      (((_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
        (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet).δ i x).1))
        (Convexity.StdSimplex.single a) =
      ((_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd.toSSetObjEquiv _ x.1)
        (Convexity.StdSimplex.single (i.succAbove a)) := by
  change ((_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd.toSSetObjEquiv _
      ((TopCat.toSSet.obj (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd).δ i x.1))
        (Convexity.StdSimplex.single a) = _
  rw [TopCat.toSSetObjEquiv_δ_apply, Convexity.StdSimplex.map_single]

/-- 取顶点载体与取余维一的面严格可交换。 -/
lemma standardFacetCarrierAtFace_delta (d n : ℕ) (i : Fin (n + 2))
    (x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet) _⦋n + 1⦌)
    (A : NonemptyFiniteChains (ULift.{0} (Fin (n + 1)))) :
    standardFacetCarrierAtFace d
        ((_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
          (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet).δ i x) A =
      standardFacetCarrierAtFace d x
        (A.map (standardFaceVertexOrderHom n i)) := by
  ext j
  simp only [standardFacetCarrierAtFace, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · intro h b hb
    rw [NonemptyFiniteChains.mem_map_iff] at hb
    obtain ⟨a, ha, rfl⟩ := hb
    simpa only [standardFaceVertexOrderHom_apply, ULift.down_up,
      coverSmallFacet_toSSetObjEquiv_delta_vertex] using h a ha
  · intro h a ha
    have hb := h (standardFaceVertexOrderHom n i a)
      ((NonemptyFiniteChains.mem_map_iff A (standardFaceVertexOrderHom n i) _).mpr
        ⟨a, ha, rfl⟩)
    simpa only [standardFaceVertexOrderHom_apply, ULift.down_up,
      coverSmallFacet_toSSetObjEquiv_delta_vertex] using hb

lemma standardFacetComplementCarrierMax_delta (d n : ℕ) (i : Fin (n + 2))
    (x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet) _⦋n + 1⦌)
    (A : NonemptyFiniteChains (ULift.{0} (Fin (n + 1)))) :
    standardFacetComplementCarrierMax d
        ((_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
          (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet).δ i x) A =
      standardFacetComplementCarrierMax d x
        (A.map (standardFaceVertexOrderHom n i)) := by
  have hcomp : standardFacetComplementCarrier d
      ((_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
        (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet).δ i x) A =
      standardFacetComplementCarrier d x
        (A.map (standardFaceVertexOrderHom n i)) :=
    congrArg (fun s : Finset (Fin (d + 1)) ↦ sᶜ)
      (standardFacetCarrierAtFace_delta d n i x A)
  unfold standardFacetComplementCarrierMax
  simp only [hcomp]

/-- 载体映射关于链复形微分中出现的余维一面映射
具有自然性。 -/
lemma standardFacetCarrierSimplexMap_delta (d n : ℕ) (i : Fin (n + 2))
    (x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet) _⦋n + 1⦌) :
    SimplexCategory.sd.{0}.map (SimplexCategory.δ i) ≫
        standardFacetCarrierSimplexMap d x =
      standardFacetCarrierSimplexMap d
        ((_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
          (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet).δ i x) := by
  ext q F
  apply SSet.stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext r
  change (SSet.stdSimplex.objEquiv
      ((standardFacetCarrierSimplexMap d x).app _
        ((SimplexCategory.sd.{0}.map (SimplexCategory.δ i)).app _ F))).toOrderHom r =
    (SSet.stdSimplex.objEquiv
      ((standardFacetCarrierSimplexMap d
        ((_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
          (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet).δ i x)).app _
            F)).toOrderHom r
  change standardFacetComplementCarrierMax d x
      ((F.obj r).map (standardFaceVertexOrderHom n i)) =
    standardFacetComplementCarrierMax d
      ((_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
        (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet).δ i x)
      (F.obj r)
  exact (standardFacetComplementCarrierMax_delta d n i x (F.obj r)).symm

lemma standardFacetCarrierBoundarySimplexMap_delta (d n : ℕ) (i : Fin (n + 2))
    (x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet) _⦋n + 1⦌) :
    SimplexCategory.sd.{0}.map (SimplexCategory.δ i) ≫
        standardFacetCarrierBoundarySimplexMap d x =
      standardFacetCarrierBoundarySimplexMap d
        ((_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
          (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet).δ i x) := by
  apply (cancel_mono (∂Δ[d]).ι).mp
  simpa only [Category.assoc,
    standardFacetCarrierBoundarySimplexMap_comp_inclusion] using
      standardFacetCarrierSimplexMap_delta d n i x

/-- 与单个从属于覆盖的单纯形相伴的带符号重心载体链。 -/
def standardFacetCarrierSimplexChain (d n : ℕ)
    (x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet) _⦋n⦌) :
    AddCommGrpCat.of ℤ ⟶ ((∂Δ[d] : SSet.{0}).chainComplex
      (AddCommGrpCat.of ℤ)).X n :=
  _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.subdividedSimplexFundamentalChain n ≫
    (SSet.chainComplexMap (standardFacetCarrierBoundarySimplexMap d x)
      (AddCommGrpCat.of ℤ)).f n

/-- 在从属于覆盖的整数系数小链上逐次定义的载体映射。 -/
def standardFacetCarrierComponent (d n : ℕ) :
    (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.CoverSmallIntegralSingularChainComplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d)).X n ⟶
    ((∂Δ[d] : SSet.{0}).chainComplex (AddCommGrpCat.of ℤ)).X n :=
  Sigma.desc (standardFacetCarrierSimplexChain d n)

@[reassoc (attr := simp)]
lemma iota_standardFacetCarrierComponent (d n : ℕ)
    (x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet) _⦋n⦌) :
    (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet).ιChainComplex x ≫
        standardFacetCarrierComponent d n =
      standardFacetCarrierSimplexChain d n x :=
  Sigma.ι_comp_desc _ _

lemma standardFacetCarrierComponent_comm_d (d n : ℕ) :
    standardFacetCarrierComponent d (n + 1) ≫
        ((∂Δ[d] : SSet.{0}).chainComplex
          (AddCommGrpCat.of ℤ)).d (n + 1) n =
      (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.CoverSmallIntegralSingularChainComplex
        (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd
        (standardPuncturedFacetCover d)).d (n + 1) n ≫
          standardFacetCarrierComponent d n := by
  let K := (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
    (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet)
  apply K.chainComplex_hom_ext
  intro x
  rw [← Category.assoc, iota_standardFacetCarrierComponent, standardFacetCarrierSimplexChain,
    Category.assoc, (SSet.chainComplexMap (standardFacetCarrierBoundarySimplexMap d x)
      (AddCommGrpCat.of ℤ)).comm (n + 1) n, ← Category.assoc,
    _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricOuterFaces.barycentricFundamentalBoundaryIdentity n, _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.subdividedSimplexAlternatingFaceChain,
    Preadditive.sum_comp]
  simp_rw [Preadditive.zsmul_comp, Category.assoc]
  rw [← Category.assoc, SSet.ιChainComplex_d, Preadditive.sum_comp]
  dsimp only [K]
  simp_rw [Preadditive.zsmul_comp, iota_standardFacetCarrierComponent]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [standardFacetCarrierSimplexChain]
  have hcomp :
      (SSet.chainComplexMap
          (SimplexCategory.sd.{0}.map (SimplexCategory.δ i))
          (AddCommGrpCat.of ℤ)).f n ≫
        (SSet.chainComplexMap (standardFacetCarrierBoundarySimplexMap d x)
          (AddCommGrpCat.of ℤ)).f n =
      (SSet.chainComplexMap
          (standardFacetCarrierBoundarySimplexMap d
            ((_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
              (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd
              (standardPuncturedFacetCover d) : SSet).δ i x))
          (AddCommGrpCat.of ℤ)).f n := by
    have hn := congrArg (fun f ↦ f.f n) (((SSet.chainComplexFunctor AddCommGrpCat).obj
      (AddCommGrpCat.of ℤ)).congr_map (standardFacetCarrierBoundarySimplexMap_delta d n i x))
    rwa [Functor.map_comp] at hn
  simp only [hcomp]

/-- 从有限覆盖的整数系数小链到单纯球面链复形的载体链映射。 -/
def standardFacetCarrierChainMap (d : ℕ) :
    _root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.CoverSmallIntegralSingularChainComplex
        (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) ⟶
      ((∂Δ[d] : SSet.{0}).chainComplex (AddCommGrpCat.of ℤ)) :=
  ChainComplex.ofHom (standardFacetCarrierComponent d)
    (standardFacetCarrierComponent_comm_d d)

@[simp]
lemma standardFacetCarrierChainMap_f (d n : ℕ) :
    (standardFacetCarrierChainMap d).f n = standardFacetCarrierComponent d n :=
  rfl

/-- 对仿射边界单纯形所遗漏的每个顶点，该单纯形都包含在
以该顶点为指标的面覆盖成员中。 -/
lemma standardAffineBoundarySimplex_image_subset_facetCover
    (d n : ℕ) (y : (∂Δ[d] : SSet.{0}) _⦋n⦌)
    (i : Fin (d + 1)) (hi : i ∉ Set.range y.1) :
    Set.range ((_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd.toSSetObjEquiv _
      ((_root_.OAI.AlgebraicTopology.LocalHomology.SphereAffineBoundary.Singular.standardAffineBoundarySimplicialMap d).app _ y)) ⊆
        standardPuncturedFacetCover d i := by
  rintro _ ⟨t, rfl⟩
  let w := Convexity.StdSimplex.map y.1 t
  obtain ⟨j, hj⟩ := stdSimplex_exists_pos w
  refine ⟨j, ?_⟩
  change standardExtendedCoordinate d i (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.standardAffineSimplex d w) <
    standardExtendedCoordinate d j (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.standardAffineSimplex d w)
  rw [standardExtendedCoordinate_standardAffineSimplex,
    standardExtendedCoordinate_standardAffineSimplex]
  have hzero : w i = 0 :=
    _root_.OAI.AlgebraicTopology.LocalHomology.SphereAffineBoundary.Singular.stdSimplex_map_apply_eq_zero_of_notMem_range y.1 t i hi
  linarith

/-- 单纯形的载体的仿射实现落在所有包含该单纯形的
覆盖成员的交集中。 -/
lemma standardFacetCarrierAffine_image_subset_intersection
    (d : ℕ) {n : ℕ}
    (x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet) _⦋n⦌)
    (q : SimplexCategoryᵒᵖ)
    (F : (SimplexCategory.sd.{0}.obj (SimplexCategory.mk n)).obj q) :
    Set.range ((_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd.toSSetObjEquiv q
      ((standardFacetCarrierBoundarySimplexMap d x ≫
        _root_.OAI.AlgebraicTopology.LocalHomology.SphereAffineBoundary.Singular.standardAffineBoundarySimplicialMap d).app q F)) ⊆
      standardPuncturedFacetIntersectionSubspace d
        (standardFacetCarrier d x) := by
  rintro _ ⟨t, rfl⟩ i hi
  exact standardAffineBoundarySimplex_image_subset_facetCover
    d q.unop.len ((standardFacetCarrierBoundarySimplexMap d x).app q F) i
      (standardFacetCarrierBoundarySimplexMap_avoids_carrier d x F i hi) ⟨t, rfl⟩

/-- 将仿射载体映射提升到为其源单纯形指定的
可缩交集中。 -/
def standardFacetCarrierAffineIntersectionMap
    (d : ℕ) {n : ℕ}
    (x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet) _⦋n⦌) :
    SimplexCategory.sd.{0}.obj (SimplexCategory.mk n) ⟶
      TopCat.toSSet.obj (TopCat.of
        (standardPuncturedFacetIntersectionSubspace d
          (standardFacetCarrier d x))) :=
  _root_.OAI.AlgebraicTopology.Singular.SubsetChains.singularSimplicialMapLiftToSubset _ (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd _
    (standardFacetCarrierBoundarySimplexMap d x ≫
      _root_.OAI.AlgebraicTopology.LocalHomology.SphereAffineBoundary.Singular.standardAffineBoundarySimplicialMap d)
    (standardFacetCarrierAffine_image_subset_intersection d x)

/-- 限制各自指定的面覆盖成员的交集后，提升所得的仿射载体映射
与取面相容。 -/
lemma standardFacetCarrierAffineIntersectionMap_delta
    (d n : ℕ) (i : Fin (n + 2))
    (x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet) _⦋n + 1⦌) :
    standardFacetCarrierAffineIntersectionMap d
        ((_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
          (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet).δ i x) ≫
      TopCat.toSSet.map (standardPuncturedFacetIntersectionMapOfSubset d
        (standardFacetCarrier_mono_delta d n i x)) =
    SimplexCategory.sd.{0}.map (SimplexCategory.δ i) ≫
      standardFacetCarrierAffineIntersectionMap d x := by
  let hsub := standardFacetCarrier_mono_delta d n i x
  change standardFacetCarrier d x ⊆
    standardFacetCarrier d
      ((_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
        (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet).δ i x) at hsub
  change standardFacetCarrierAffineIntersectionMap d
        ((_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
          (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet).δ i x) ≫
      TopCat.toSSet.map (standardPuncturedFacetIntersectionMapOfSubset d hsub) = _
  apply _root_.OAI.AlgebraicTopology.Singular.SubsetChains.singularSimplicialMapToSubset_ext _ (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd
    (standardPuncturedFacetIntersectionSubspace d (standardFacetCarrier d x))
  calc
    _ = standardFacetCarrierAffineIntersectionMap d
          ((_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
            (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd
              (standardPuncturedFacetCover d) : SSet).δ i x) ≫
        TopCat.toSSet.map
          (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.topologicalSubsetInclusion (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd
            (standardPuncturedFacetIntersectionSubspace d
              (standardFacetCarrier d
                ((_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
                  (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd
                    (standardPuncturedFacetCover d) : SSet).δ i x)))) := by
          rw [Category.assoc, ← Functor.map_comp,
            standardPuncturedFacetIntersectionMapOfSubset_comp_inclusion]
    _ = standardFacetCarrierBoundarySimplexMap d
          ((_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
            (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd
              (standardPuncturedFacetCover d) : SSet).δ i x) ≫
        _root_.OAI.AlgebraicTopology.LocalHomology.SphereAffineBoundary.Singular.standardAffineBoundarySimplicialMap d := by
          unfold standardFacetCarrierAffineIntersectionMap
          rw [_root_.OAI.AlgebraicTopology.Singular.SubsetChains.singularSimplicialMapLiftToSubset_comp_inclusion]
    _ = SimplexCategory.sd.{0}.map (SimplexCategory.δ i) ≫
          standardFacetCarrierBoundarySimplexMap d x ≫
            _root_.OAI.AlgebraicTopology.LocalHomology.SphereAffineBoundary.Singular.standardAffineBoundarySimplicialMap d := by
      rw [← Category.assoc, standardFacetCarrierBoundarySimplexMap_delta]
    _ = _ := by
      unfold standardFacetCarrierAffineIntersectionMap
      rw [Category.assoc,
        _root_.OAI.AlgebraicTopology.Singular.SubsetChains.singularSimplicialMapLiftToSubset_comp_inclusion]

/-- 在指定的面覆盖成员交集中，取仿射载体链与
原奇异单纯形经细分再取末顶点所得链之差。 -/
def standardFacetCarrierIntersectionDiscrepancy
    (d n : ℕ)
    (x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet) _⦋n⦌) :
    AddCommGrpCat.of ℤ ⟶
      ((TopCat.toSSet.obj (TopCat.of
        (standardPuncturedFacetIntersectionSubspace d
          (standardFacetCarrier d x)))).chainComplex
            (AddCommGrpCat.of ℤ)).X n :=
  _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.subdividedSimplexFundamentalChain n ≫
      (SSet.chainComplexMap (standardFacetCarrierAffineIntersectionMap d x)
        (AddCommGrpCat.of ℤ)).f n -
    _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.subdividedSimplexFundamentalChain n ≫
      (SSet.chainComplexMap
        (standardFacetCarrierSourceSubdivisionIntersectionMap d x)
        (AddCommGrpCat.of ℤ)).f n

/-- 将各个面的差异链都限制到为原单纯形指定的交集中，
再取交错和。 -/
def standardFacetCarrierIntersectionDiscrepancyFaces
    (d n : ℕ)
    (x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet) _⦋n + 1⦌) :
    AddCommGrpCat.of ℤ ⟶
      ((TopCat.toSSet.obj (TopCat.of
        (standardPuncturedFacetIntersectionSubspace d
          (standardFacetCarrier d x)))).chainComplex
            (AddCommGrpCat.of ℤ)).X n :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
    (standardFacetCarrierIntersectionDiscrepancy d n
      ((_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
        (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd
          (standardPuncturedFacetCover d) : SSet).δ i x) ≫
      (SSet.chainComplexMap
        (TopCat.toSSet.map (standardPuncturedFacetIntersectionMapOfSubset d
          (standardFacetCarrier_mono_delta d n i x)))
        (AddCommGrpCat.of ℤ)).f n)

lemma standardFacetCarrierAffineIntersectionChain_boundary
    (d n : ℕ)
    (x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet) _⦋n + 1⦌) :
    (_root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.subdividedSimplexFundamentalChain (n + 1) ≫
        (SSet.chainComplexMap (standardFacetCarrierAffineIntersectionMap d x)
          (AddCommGrpCat.of ℤ)).f (n + 1)) ≫
      ((TopCat.toSSet.obj (TopCat.of
        (standardPuncturedFacetIntersectionSubspace d
          (standardFacetCarrier d x)))).chainComplex
            (AddCommGrpCat.of ℤ)).d (n + 1) n =
    ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
      (_root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.subdividedSimplexFundamentalChain n ≫
        (SSet.chainComplexMap
          (standardFacetCarrierAffineIntersectionMap d
            ((_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
              (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd
                (standardPuncturedFacetCover d) : SSet).δ i x))
          (AddCommGrpCat.of ℤ)).f n ≫
        (SSet.chainComplexMap
          (TopCat.toSSet.map (standardPuncturedFacetIntersectionMapOfSubset d
            (standardFacetCarrier_mono_delta d n i x)))
          (AddCommGrpCat.of ℤ)).f n) := by
  rw [Category.assoc, (SSet.chainComplexMap (standardFacetCarrierAffineIntersectionMap d x)
    (AddCommGrpCat.of ℤ)).comm, ← Category.assoc, _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricOuterFaces.barycentricFundamentalBoundaryIdentity n,
    _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.subdividedSimplexAlternatingFaceChain, Preadditive.sum_comp]
  simp only [Preadditive.zsmul_comp, Category.assoc]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  apply congrArg (fun k ↦ ((-1 : ℤ) ^ i.val) •
    (_root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.subdividedSimplexFundamentalChain n ≫ k))
  have hmap := ((SSet.chainComplexFunctor AddCommGrpCat).obj (AddCommGrpCat.of ℤ)).congr_map
    (standardFacetCarrierAffineIntersectionMap_delta d n i x)
  rw [Functor.map_comp, Functor.map_comp] at hmap
  exact congrArg (fun k ↦ k.f n) hmap.symm

lemma standardFacetCarrierSourceIntersectionChain_boundary
    (d n : ℕ)
    (x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet) _⦋n + 1⦌) :
    (_root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.subdividedSimplexFundamentalChain (n + 1) ≫
        (SSet.chainComplexMap
          (standardFacetCarrierSourceSubdivisionIntersectionMap d x)
          (AddCommGrpCat.of ℤ)).f (n + 1)) ≫
      ((TopCat.toSSet.obj (TopCat.of
        (standardPuncturedFacetIntersectionSubspace d
          (standardFacetCarrier d x)))).chainComplex
            (AddCommGrpCat.of ℤ)).d (n + 1) n =
    ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
      (_root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.subdividedSimplexFundamentalChain n ≫
        (SSet.chainComplexMap
          (standardFacetCarrierSourceSubdivisionIntersectionMap d
            ((_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
              (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd
                (standardPuncturedFacetCover d) : SSet).δ i x))
          (AddCommGrpCat.of ℤ)).f n ≫
        (SSet.chainComplexMap
          (TopCat.toSSet.map (standardPuncturedFacetIntersectionMapOfSubset d
            (standardFacetCarrier_mono_delta d n i x)))
          (AddCommGrpCat.of ℤ)).f n) := by
  rw [Category.assoc, (SSet.chainComplexMap
    (standardFacetCarrierSourceSubdivisionIntersectionMap d x)
    (AddCommGrpCat.of ℤ)).comm, ← Category.assoc, _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricOuterFaces.barycentricFundamentalBoundaryIdentity n,
    _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.subdividedSimplexAlternatingFaceChain, Preadditive.sum_comp]
  simp only [Preadditive.zsmul_comp, Category.assoc]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  apply congrArg (fun k ↦ ((-1 : ℤ) ^ i.val) •
    (_root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.subdividedSimplexFundamentalChain n ≫ k))
  have hmap := ((SSet.chainComplexFunctor AddCommGrpCat).obj (AddCommGrpCat.of ℤ)).congr_map
    (standardFacetCarrierSourceSubdivisionIntersectionMap_delta d n i x)
  rw [Functor.map_comp, Functor.map_comp] at hmap
  exact congrArg (fun k ↦ k.f n) hmap.symm

/-- 差异链的边界等于限制后的各个面的差异链的交错和。 -/
lemma standardFacetCarrierIntersectionDiscrepancy_boundary
    (d n : ℕ)
    (x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet) _⦋n + 1⦌) :
    standardFacetCarrierIntersectionDiscrepancy d (n + 1) x ≫
      ((TopCat.toSSet.obj (TopCat.of
        (standardPuncturedFacetIntersectionSubspace d
          (standardFacetCarrier d x)))).chainComplex
            (AddCommGrpCat.of ℤ)).d (n + 1) n =
      standardFacetCarrierIntersectionDiscrepancyFaces d n x := by
  rw [standardFacetCarrierIntersectionDiscrepancy, Preadditive.sub_comp,
    standardFacetCarrierAffineIntersectionChain_boundary,
    standardFacetCarrierSourceIntersectionChain_boundary,
    standardFacetCarrierIntersectionDiscrepancyFaces, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [standardFacetCarrierIntersectionDiscrepancy]
  simp only [smul_sub, Preadditive.sub_comp, Category.assoc]

/-- 由指定的载体交集到去心坐标空间的包含映射
诱导的链映射。 -/
def standardFacetCarrierIntersectionChainInclusion
    (d : ℕ) {n : ℕ}
    (x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet) _⦋n⦌) :
    (TopCat.toSSet.obj (TopCat.of
        (standardPuncturedFacetIntersectionSubspace d
          (standardFacetCarrier d x)))).chainComplex
          (AddCommGrpCat.of ℤ) ⟶
      (TopCat.toSSet.obj (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd).chainComplex
        (AddCommGrpCat.of ℤ) :=
  SSet.chainComplexMap
    (TopCat.toSSet.map
      (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.topologicalSubsetInclusion (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd
        (standardPuncturedFacetIntersectionSubspace d
          (standardFacetCarrier d x))))
    (AddCommGrpCat.of ℤ)

/-- 将载体差异链视为去心环境空间中的链。 -/
def standardFacetCarrierDiscrepancySimplexChain
    (d n : ℕ)
    (x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet) _⦋n⦌) :
    AddCommGrpCat.of ℤ ⟶
      ((TopCat.toSSet.obj (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd).chainComplex
        (AddCommGrpCat.of ℤ)).X n :=
  standardFacetCarrierIntersectionDiscrepancy d n x ≫
    (standardFacetCarrierIntersectionChainInclusion d x).f n

/-- 在从属于覆盖的整数系数小链上逐次定义的环境空间差异算子。 -/
def standardFacetCarrierDiscrepancyComponent (d n : ℕ) :
    (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.CoverSmallIntegralSingularChainComplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d)).X n ⟶
    ((TopCat.toSSet.obj (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd).chainComplex
      (AddCommGrpCat.of ℤ)).X n :=
  Sigma.desc (standardFacetCarrierDiscrepancySimplexChain d n)

@[reassoc (attr := simp)]
lemma iota_standardFacetCarrierDiscrepancyComponent
    (d n : ℕ)
    (x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet) _⦋n⦌) :
    (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet).ιChainComplex x ≫
      standardFacetCarrierDiscrepancyComponent d n =
    standardFacetCarrierDiscrepancySimplexChain d n x :=
  Sigma.ι_comp_desc _ _

lemma standardFacetCarrierDiscrepancyFaces_comp_inclusion
    (d n : ℕ)
    (x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet) _⦋n + 1⦌) :
    standardFacetCarrierIntersectionDiscrepancyFaces d n x ≫
        (standardFacetCarrierIntersectionChainInclusion d x).f n =
      (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
        (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet).ιChainComplex x ≫
        (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.CoverSmallIntegralSingularChainComplex
          (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd
            (standardPuncturedFacetCover d)).d (n + 1) n ≫
          standardFacetCarrierDiscrepancyComponent d n := by
  rw [standardFacetCarrierIntersectionDiscrepancyFaces,
    Preadditive.sum_comp]
  rw [← Category.assoc, SSet.ιChainComplex_d, Preadditive.sum_comp]
  simp only [Preadditive.zsmul_comp,
    iota_standardFacetCarrierDiscrepancyComponent,
    standardFacetCarrierDiscrepancySimplexChain]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  apply congrArg (fun k ↦ ((-1 : ℤ) ^ i.val) • k)
  let F := (SSet.chainComplexFunctor AddCommGrpCat).obj (AddCommGrpCat.of ℤ)
  have hsset := TopCat.toSSet.congr_map
    (standardPuncturedFacetIntersectionMapOfSubset_comp_inclusion d
      (standardFacetCarrier_mono_delta d n i x))
  have hchain :
      SSet.chainComplexMap
          (TopCat.toSSet.map (standardPuncturedFacetIntersectionMapOfSubset d
            (standardFacetCarrier_mono_delta d n i x)))
          (AddCommGrpCat.of ℤ) ≫
        standardFacetCarrierIntersectionChainInclusion d x =
      standardFacetCarrierIntersectionChainInclusion d
        ((_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
          (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd
            (standardPuncturedFacetCover d) : SSet).δ i x) := by
    rw [Functor.map_comp] at hsset
    change F.map _ ≫ F.map _ = F.map _
    rw [← Functor.map_comp]
    exact F.congr_map hsset
  have hn := congrArg (fun k ↦ k.f n) hchain
  simpa only [HomologicalComplex.comp_f, Category.assoc] using congrArg
    (fun k ↦ standardFacetCarrierIntersectionDiscrepancy d n
      ((_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
        (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd
          (standardPuncturedFacetCover d) : SSet).δ i x) ≫ k) hn

/-- 环境空间中的载体差异算子与奇异链微分可交换。 -/
lemma standardFacetCarrierDiscrepancyComponent_comm_d (d n : ℕ) :
    standardFacetCarrierDiscrepancyComponent d (n + 1) ≫
        ((TopCat.toSSet.obj (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd).chainComplex
          (AddCommGrpCat.of ℤ)).d (n + 1) n =
      (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.CoverSmallIntegralSingularChainComplex
        (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd
          (standardPuncturedFacetCover d)).d (n + 1) n ≫
        standardFacetCarrierDiscrepancyComponent d n := by
  apply (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
    (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd
      (standardPuncturedFacetCover d) : SSet).chainComplex_hom_ext
  intro x
  rw [← Category.assoc, iota_standardFacetCarrierDiscrepancyComponent,
    standardFacetCarrierDiscrepancySimplexChain, Category.assoc,
    (standardFacetCarrierIntersectionChainInclusion d x).comm, ← Category.assoc,
    standardFacetCarrierIntersectionDiscrepancy_boundary]
  exact standardFacetCarrierDiscrepancyFaces_comp_inclusion d n x

/-- 将载体差异算子视为从覆盖小链到环境空间的奇异链
的链映射。 -/
def standardFacetCarrierDiscrepancyChainMap (d : ℕ) :
    _root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.CoverSmallIntegralSingularChainComplex
        (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) ⟶
      (TopCat.toSSet.obj (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd).chainComplex
        (AddCommGrpCat.of ℤ) :=
  ChainComplex.ofHom (standardFacetCarrierDiscrepancyComponent d)
    (standardFacetCarrierDiscrepancyComponent_comm_d d)

@[simp]
lemma standardFacetCarrierDiscrepancyChainMap_f (d n : ℕ) :
    (standardFacetCarrierDiscrepancyChainMap d).f n =
      standardFacetCarrierDiscrepancyComponent d n :=
  rfl

/-- 一族局部载体棱柱，为每个从属于覆盖的单纯形指定
一条次数高一次的链。 -/
abbrev StandardFacetCarrierPrismFamily (d : ℕ) :=
  ∀ (n : ℕ)
    (x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet) _⦋n⦌),
    AddCommGrpCat.of ℤ ⟶
      ((TopCat.toSSet.obj (TopCat.of
        (standardPuncturedFacetIntersectionSubspace d
          (standardFacetCarrier d x)))).chainComplex
            (AddCommGrpCat.of ℤ)).X (n + 1)

/-- 设 `σ` 是 `ℝ^d \ {0}` 中从属于标准面覆盖的 `(n+1)` 维单纯形，
`P` 为一族局部棱柱链。这个整数系数链为 `∑_i (-1)^i P(∂_i σ)`。求和前将每一项都
映入所有包含 `σ` 的覆盖成员的交集中。 -/
def standardFacetCarrierPrismFaces
    (d : ℕ) (P : StandardFacetCarrierPrismFamily d) (n : ℕ)
    (x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet) _⦋n + 1⦌) :
    AddCommGrpCat.of ℤ ⟶
      ((TopCat.toSSet.obj (TopCat.of
        (standardPuncturedFacetIntersectionSubspace d
          (standardFacetCarrier d x)))).chainComplex
            (AddCommGrpCat.of ℤ)).X (n + 1) :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
    (P n ((_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd
        (standardPuncturedFacetCover d) : SSet).δ i x) ≫
      (SSet.chainComplexMap
        (TopCat.toSSet.map (standardPuncturedFacetIntersectionMapOfSubset d
          (standardFacetCarrier_mono_delta d n i x)))
        (AddCommGrpCat.of ℤ)).f (n + 1))

/-- 将单条局部棱柱链映入去心环境坐标空间。 -/
def standardFacetCarrierPrismSimplexChain
    (d : ℕ) (P : StandardFacetCarrierPrismFamily d) (n : ℕ)
    (x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet) _⦋n⦌) :
    AddCommGrpCat.of ℤ ⟶
      ((TopCat.toSSet.obj (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd).chainComplex
        (AddCommGrpCat.of ℤ)).X (n + 1) :=
  P n x ≫ (standardFacetCarrierIntersectionChainInclusion d x).f (n + 1)

/-- 由局部棱柱链诱导的整体升次载体棱柱算子。 -/
def standardFacetCarrierPrismComponent
    (d : ℕ) (P : StandardFacetCarrierPrismFamily d) (n : ℕ) :
    (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.CoverSmallIntegralSingularChainComplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d)).X n ⟶
    ((TopCat.toSSet.obj (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd).chainComplex
      (AddCommGrpCat.of ℤ)).X (n + 1) :=
  Sigma.desc (standardFacetCarrierPrismSimplexChain d P n)

@[reassoc (attr := simp)]
lemma iota_standardFacetCarrierPrismComponent
    (d : ℕ) (P : StandardFacetCarrierPrismFamily d) (n : ℕ)
    (x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet) _⦋n⦌) :
    (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet).ιChainComplex x ≫
      standardFacetCarrierPrismComponent d P n =
    standardFacetCarrierPrismSimplexChain d P n x :=
  Sigma.ι_comp_desc _ _

lemma standardFacetCarrierPrismFaces_comp_inclusion
    (d : ℕ) (P : StandardFacetCarrierPrismFamily d) (n : ℕ)
    (x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet) _⦋n + 1⦌) :
    standardFacetCarrierPrismFaces d P n x ≫
        (standardFacetCarrierIntersectionChainInclusion d x).f (n + 1) =
      (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
        (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet).ιChainComplex x ≫
        (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.CoverSmallIntegralSingularChainComplex
          (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd
            (standardPuncturedFacetCover d)).d (n + 1) n ≫
          standardFacetCarrierPrismComponent d P n := by
  rw [standardFacetCarrierPrismFaces, Preadditive.sum_comp]
  rw [← Category.assoc, SSet.ιChainComplex_d, Preadditive.sum_comp]
  simp only [Preadditive.zsmul_comp,
    iota_standardFacetCarrierPrismComponent,
    standardFacetCarrierPrismSimplexChain]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  apply congrArg (fun k ↦ ((-1 : ℤ) ^ i.val) • k)
  let F := (SSet.chainComplexFunctor AddCommGrpCat).obj (AddCommGrpCat.of ℤ)
  have hsset := TopCat.toSSet.congr_map
    (standardPuncturedFacetIntersectionMapOfSubset_comp_inclusion d
      (standardFacetCarrier_mono_delta d n i x))
  have hchain :
      SSet.chainComplexMap
          (TopCat.toSSet.map (standardPuncturedFacetIntersectionMapOfSubset d
            (standardFacetCarrier_mono_delta d n i x)))
          (AddCommGrpCat.of ℤ) ≫
        standardFacetCarrierIntersectionChainInclusion d x =
      standardFacetCarrierIntersectionChainInclusion d
        ((_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
          (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd
            (standardPuncturedFacetCover d) : SSet).δ i x) := by
    rw [Functor.map_comp] at hsset
    change F.map _ ≫ F.map _ = F.map _
    rw [← Functor.map_comp]
    exact F.congr_map hsset
  have hn := congrArg (fun k ↦ k.f (n + 1)) hchain
  simpa only [HomologicalComplex.comp_f, Category.assoc] using congrArg
    (fun k ↦ P n
      ((_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
        (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd
          (standardPuncturedFacetCover d) : SSet).δ i x) ≫ k) hn

/-- 各局部零次棱柱等式合并得到环境空间中的同伦等式。 -/
lemma standardFacetCarrierPrismComponent_boundary_zero
    (d : ℕ) (P : StandardFacetCarrierPrismFamily d)
    (h : ∀ x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet) _⦋0⦌,
      standardFacetCarrierIntersectionDiscrepancy d 0 x =
        P 0 x ≫
          ((TopCat.toSSet.obj (TopCat.of
            (standardPuncturedFacetIntersectionSubspace d
              (standardFacetCarrier d x)))).chainComplex
                (AddCommGrpCat.of ℤ)).d 1 0) :
    (standardFacetCarrierDiscrepancyChainMap d).f 0 =
      standardFacetCarrierPrismComponent d P 0 ≫
        ((TopCat.toSSet.obj (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd).chainComplex
          (AddCommGrpCat.of ℤ)).d 1 0 := by
  apply (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
    (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd
      (standardPuncturedFacetCover d) : SSet).chainComplex_hom_ext
  intro x
  rw [standardFacetCarrierDiscrepancyChainMap_f,
    iota_standardFacetCarrierDiscrepancyComponent,
    standardFacetCarrierDiscrepancySimplexChain, ← Category.assoc,
    iota_standardFacetCarrierPrismComponent, standardFacetCarrierPrismSimplexChain,
    Category.assoc, (standardFacetCarrierIntersectionChainInclusion d x).comm,
    ← Category.assoc, h]

/-- 各局部正次数棱柱等式合并得到环境空间中的同伦等式。 -/
lemma standardFacetCarrierPrismComponent_boundary_succ
    (d : ℕ) (P : StandardFacetCarrierPrismFamily d) (n : ℕ)
    (h : ∀ x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet) _⦋n + 1⦌,
      standardFacetCarrierIntersectionDiscrepancy d (n + 1) x =
        P (n + 1) x ≫
            ((TopCat.toSSet.obj (TopCat.of
              (standardPuncturedFacetIntersectionSubspace d
                (standardFacetCarrier d x)))).chainComplex
                  (AddCommGrpCat.of ℤ)).d (n + 2) (n + 1) +
          standardFacetCarrierPrismFaces d P n x) :
    (standardFacetCarrierDiscrepancyChainMap d).f (n + 1) =
      (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.CoverSmallIntegralSingularChainComplex
        (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd
          (standardPuncturedFacetCover d)).d (n + 1) n ≫
          standardFacetCarrierPrismComponent d P n +
        standardFacetCarrierPrismComponent d P (n + 1) ≫
          ((TopCat.toSSet.obj (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd).chainComplex
            (AddCommGrpCat.of ℤ)).d (n + 2) (n + 1) := by
  apply (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
    (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd
      (standardPuncturedFacetCover d) : SSet).chainComplex_hom_ext
  intro x
  simp only [Preadditive.comp_add]
  rw [standardFacetCarrierDiscrepancyChainMap_f,
    iota_standardFacetCarrierDiscrepancyComponent,
    standardFacetCarrierDiscrepancySimplexChain, h, add_comm
    (P (n + 1) x ≫
      ((TopCat.toSSet.obj (TopCat.of
        (standardPuncturedFacetIntersectionSubspace d
          (standardFacetCarrier d x)))).chainComplex
            (AddCommGrpCat.of ℤ)).d (n + 2) (n + 1))
    (standardFacetCarrierPrismFaces d P n x), Preadditive.add_comp]
  apply congrArg₂ (fun a b ↦ a + b)
  · exact standardFacetCarrierPrismFaces_comp_inclusion d P n x
  · rw [← Category.assoc, iota_standardFacetCarrierPrismComponent,
      standardFacetCarrierPrismSimplexChain]
    calc
      (P (n + 1) x ≫
          ((TopCat.toSSet.obj (TopCat.of
            (standardPuncturedFacetIntersectionSubspace d
              (standardFacetCarrier d x)))).chainComplex
                (AddCommGrpCat.of ℤ)).d (n + 2) (n + 1)) ≫
            (standardFacetCarrierIntersectionChainInclusion d x).f (n + 1) =
        P (n + 1) x ≫
          (((TopCat.toSSet.obj (TopCat.of
            (standardPuncturedFacetIntersectionSubspace d
              (standardFacetCarrier d x)))).chainComplex
                (AddCommGrpCat.of ℤ)).d (n + 2) (n + 1) ≫
            (standardFacetCarrierIntersectionChainInclusion d x).f (n + 1)) :=
          Category.assoc _ _ _
      _ = P (n + 1) x ≫
          ((standardFacetCarrierIntersectionChainInclusion d x).f (n + 2) ≫
            ((TopCat.toSSet.obj (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd).chainComplex
              (AddCommGrpCat.of ℤ)).d (n + 2) (n + 1)) := by
            rw [(standardFacetCarrierIntersectionChainInclusion d x).comm]
      _ = (P (n + 1) x ≫
          (standardFacetCarrierIntersectionChainInclusion d x).f (n + 2)) ≫
            ((TopCat.toSSet.obj (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd).chainComplex
              (AddCommGrpCat.of ℤ)).d (n + 2) (n + 1) :=
          (Category.assoc _ _ _).symm

/-- 零次差异链在相应的可缩载体交集的各个连通分支上
增广均为零。 -/
lemma standardFacetCarrierIntersectionDiscrepancy_zero_augmentation
    (d : ℕ)
    (x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet) _⦋0⦌) :
    standardFacetCarrierIntersectionDiscrepancy d 0 x ≫
      SSet.π₀.fromChainComplexXZero
        (TopCat.toSSet.obj (TopCat.of
          (standardPuncturedFacetIntersectionSubspace d
            (standardFacetCarrier d x))))
        (AddCommGrpCat.of ℤ) = 0 := by
  let I := standardFacetCarrier d x
  have hI : I.Nonempty := standardFacetCarrier_nonempty d x
  have hproper : I ≠ Finset.univ := standardFacetCarrier_ne_univ d x
  let : ContractibleSpace
      (standardPuncturedFacetIntersectionSubspace d I) :=
    standardPuncturedFacetIntersectionSubspace_contractibleSpace d I hI hproper
  rw [standardFacetCarrierIntersectionDiscrepancy, Preadditive.sub_comp,
    _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.subdividedSimplexFundamentalChain]
  simp
  have heq :
      SSet.π₀.mk
        ((standardFacetCarrierAffineIntersectionMap d x).app _
          (_root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.permutationMaximalFlagSimplex (1 : Equiv.Perm (Fin 1)))) =
      SSet.π₀.mk
        ((standardFacetCarrierSourceSubdivisionIntersectionMap d x).app _
          (_root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.permutationMaximalFlagSimplex (1 : Equiv.Perm (Fin 1)))) :=
    Subsingleton.elim _ _
  rw [heq, sub_self]

/-- 零次局部差异链在其载体交集中有一条一维链
作为填充。 -/
lemma exists_standardFacetCarrierIntersectionPrism_zero
    (d : ℕ)
    (x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet) _⦋0⦌) :
    ∃ p : AddCommGrpCat.of ℤ ⟶
        ((TopCat.toSSet.obj (TopCat.of
          (standardPuncturedFacetIntersectionSubspace d
            (standardFacetCarrier d x)))).chainComplex
              (AddCommGrpCat.of ℤ)).X 1,
      p ≫ ((TopCat.toSSet.obj (TopCat.of
        (standardPuncturedFacetIntersectionSubspace d
          (standardFacetCarrier d x)))).chainComplex
            (AddCommGrpCat.of ℤ)).d 1 0 =
        standardFacetCarrierIntersectionDiscrepancy d 0 x :=
  exists_integralSingularZeroChain_filler
    (TopCat.of (standardPuncturedFacetIntersectionSubspace d
      (standardFacetCarrier d x)))
    (standardFacetCarrierIntersectionDiscrepancy d 0 x)
    (standardFacetCarrierIntersectionDiscrepancy_zero_augmentation d x)

/-- 设 `σ` 是 `ℝ^d \ {0}` 中从属于标准面覆盖的 `(n+1)` 维单纯形，
`P` 为一族局部棱柱链。这里取仿射载体链减去细分后的源链，
再减去 `∑_i (-1)^i P(∂_i σ)`。所有项都是在包含 `σ` 的全部覆盖成员
的交集中的整数系数链。 -/
def standardFacetCarrierPrismResidual
    (d : ℕ) (P : StandardFacetCarrierPrismFamily d) (n : ℕ)
    (x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet) _⦋n + 1⦌) :
    AddCommGrpCat.of ℤ ⟶
      ((TopCat.toSSet.obj (TopCat.of
        (standardPuncturedFacetIntersectionSubspace d
          (standardFacetCarrier d x)))).chainComplex
            (AddCommGrpCat.of ℤ)).X (n + 1) :=
  standardFacetCarrierIntersectionDiscrepancy d (n + 1) x -
    standardFacetCarrierPrismFaces d P n x

lemma standardFacetCarrierPrismResidual_comp_inclusion
    (d : ℕ) (P : StandardFacetCarrierPrismFamily d) (n : ℕ)
    (x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet) _⦋n + 1⦌) :
    standardFacetCarrierPrismResidual d P n x ≫
        (standardFacetCarrierIntersectionChainInclusion d x).f (n + 1) =
      (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
        (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet).ιChainComplex x ≫
          (standardFacetCarrierDiscrepancyChainMap d).f (n + 1) -
        (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
          (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet).ιChainComplex x ≫
          (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.CoverSmallIntegralSingularChainComplex
            (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd
              (standardPuncturedFacetCover d)).d (n + 1) n ≫
            standardFacetCarrierPrismComponent d P n := by
  rw [standardFacetCarrierPrismResidual, Preadditive.sub_comp]
  apply congrArg₂ (fun a b ↦ a - b)
  · rw [standardFacetCarrierDiscrepancyChainMap_f,
      iota_standardFacetCarrierDiscrepancyComponent,
      standardFacetCarrierDiscrepancySimplexChain]
  · exact standardFacetCarrierPrismFaces_comp_inclusion d P n x

/-- 若低一次的局部棱柱等式成立，下一次的局部余项就是循环。
这是无环载体论证中的抵消步骤。 -/
lemma standardFacetCarrierPrismResidual_cycle
    (d : ℕ) (P : StandardFacetCarrierPrismFamily d) (n : ℕ)
    (hzero : n = 0 →
      ∀ x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
        (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet) _⦋0⦌,
        standardFacetCarrierIntersectionDiscrepancy d 0 x =
          P 0 x ≫
            ((TopCat.toSSet.obj (TopCat.of
              (standardPuncturedFacetIntersectionSubspace d
                (standardFacetCarrier d x)))).chainComplex
                  (AddCommGrpCat.of ℤ)).d 1 0)
    (hsucc : ∀ k, n = k + 1 →
      ∀ x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
        (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet) _⦋k + 1⦌,
        standardFacetCarrierIntersectionDiscrepancy d (k + 1) x =
          P (k + 1) x ≫
              ((TopCat.toSSet.obj (TopCat.of
                (standardPuncturedFacetIntersectionSubspace d
                  (standardFacetCarrier d x)))).chainComplex
                    (AddCommGrpCat.of ℤ)).d (k + 2) (k + 1) +
            standardFacetCarrierPrismFaces d P k x)
    (x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet) _⦋n + 1⦌) :
    standardFacetCarrierPrismResidual d P n x ≫
      ((TopCat.toSSet.obj (TopCat.of
        (standardPuncturedFacetIntersectionSubspace d
          (standardFacetCarrier d x)))).chainComplex
            (AddCommGrpCat.of ℤ)).d (n + 1) n = 0 := by
  let I := standardFacetCarrierIntersectionChainInclusion d x
  have : Mono (I.f n) := by
    dsimp [I, standardFacetCarrierIntersectionChainInclusion]
    exact _root_.OAI.AlgebraicTopology.Singular.SubsetChains.singularSubsetIntegralChainInclusionComponent_mono
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd
      (standardPuncturedFacetIntersectionSubspace d
        (standardFacetCarrier d x)) n
  apply (cancel_mono (I.f n)).mp
  rw [zero_comp]
  calc
    (standardFacetCarrierPrismResidual d P n x ≫
        ((TopCat.toSSet.obj (TopCat.of
          (standardPuncturedFacetIntersectionSubspace d
            (standardFacetCarrier d x)))).chainComplex
              (AddCommGrpCat.of ℤ)).d (n + 1) n) ≫ I.f n =
      standardFacetCarrierPrismResidual d P n x ≫
        (((TopCat.toSSet.obj (TopCat.of
          (standardPuncturedFacetIntersectionSubspace d
            (standardFacetCarrier d x)))).chainComplex
              (AddCommGrpCat.of ℤ)).d (n + 1) n ≫ I.f n) :=
        Category.assoc _ _ _
    _ = standardFacetCarrierPrismResidual d P n x ≫
        (I.f (n + 1) ≫
          ((TopCat.toSSet.obj (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd).chainComplex
            (AddCommGrpCat.of ℤ)).d (n + 1) n) := by
      rw [I.comm]
    _ = (standardFacetCarrierPrismResidual d P n x ≫ I.f (n + 1)) ≫
        ((TopCat.toSSet.obj (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd).chainComplex
          (AddCommGrpCat.of ℤ)).d (n + 1) n :=
      (Category.assoc _ _ _).symm
  rw [standardFacetCarrierPrismResidual_comp_inclusion, Preadditive.sub_comp, Category.assoc,
    (standardFacetCarrierDiscrepancyChainMap d).comm, Category.assoc, Category.assoc]
  cases n with
  | zero =>
      have hprev := standardFacetCarrierPrismComponent_boundary_zero d P
        (hzero rfl)
      rw [hprev]
      simp only [sub_self]
  | succ k =>
      have hprev := standardFacetCarrierPrismComponent_boundary_succ d P k
        (hsucc k rfl)
      rw [hprev, Preadditive.comp_add, ← Category.assoc,
        (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.CoverSmallIntegralSingularChainComplex
          (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd
            (standardPuncturedFacetCover d)).d_comp_d]
      simp only [zero_comp, zero_add, sub_self]

/-- 某一次数上的局部无环载体棱柱等式。 -/
def StandardFacetCarrierPrismEquation
    (d : ℕ) (P : StandardFacetCarrierPrismFamily d) : ℕ → Prop :=
  fun n => Nat.casesOn n
    (∀ x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet) _⦋0⦌,
      standardFacetCarrierIntersectionDiscrepancy d 0 x =
        P 0 x ≫
          ((TopCat.toSSet.obj (TopCat.of
            (standardPuncturedFacetIntersectionSubspace d
              (standardFacetCarrier d x)))).chainComplex
                (AddCommGrpCat.of ℤ)).d 1 0)
    (fun n => ∀ x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet) _⦋n + 1⦌,
      standardFacetCarrierIntersectionDiscrepancy d (n + 1) x =
        P (n + 1) x ≫
            ((TopCat.toSSet.obj (TopCat.of
              (standardPuncturedFacetIntersectionSubspace d
                (standardFacetCarrier d x)))).chainComplex
                  (AddCommGrpCat.of ℤ)).d (n + 2) (n + 1) +
          standardFacetCarrierPrismFaces d P n x)

lemma standardFacetCarrierPrismResidual_cycle_of_equation
    (d : ℕ) (P : StandardFacetCarrierPrismFamily d) (n : ℕ)
    (h : StandardFacetCarrierPrismEquation d P n)
    (x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet) _⦋n + 1⦌) :
    standardFacetCarrierPrismResidual d P n x ≫
      ((TopCat.toSSet.obj (TopCat.of
        (standardPuncturedFacetIntersectionSubspace d
          (standardFacetCarrier d x)))).chainComplex
            (AddCommGrpCat.of ℤ)).d (n + 1) n = 0 := by
  apply standardFacetCarrierPrismResidual_cycle d P n
  · rintro rfl
    exact h
  · rintro k rfl
    exact h

open scoped Classical in
/-- 为面覆盖真子族交集中的正次数循环选取填充链，并将此选取定义在所有输入上。
当输入不是循环时返回零，因而可将这一构造用于结构递归，
待递归定义完成后再证明输入为循环。 -/
def standardPuncturedFacetIntersectionIntegralTotalCycleFiller
    (d n : ℕ) (I : Finset (Fin (d + 1)))
    (hI : I.Nonempty) (hproper : I ≠ Finset.univ)
    (z : AddCommGrpCat.of ℤ ⟶
      ((TopCat.toSSet.obj (TopCat.of
        (standardPuncturedFacetIntersectionSubspace d I))).chainComplex
          (AddCommGrpCat.of ℤ)).X (n + 1)) :
    AddCommGrpCat.of ℤ ⟶
      ((TopCat.toSSet.obj (TopCat.of
        (standardPuncturedFacetIntersectionSubspace d I))).chainComplex
          (AddCommGrpCat.of ℤ)).X (n + 2) :=
  if hz : z ≫
        ((TopCat.toSSet.obj (TopCat.of
          (standardPuncturedFacetIntersectionSubspace d I))).chainComplex
            (AddCommGrpCat.of ℤ)).d (n + 1) n = 0 then
      Classical.choose
        (exists_standardPuncturedFacetIntersection_integralCycleFiller
          d n I hI hproper z hz)
    else 0

/-- 当输入为循环时，以上处处有定义的选取函数给出的填充链具有指定的边界。 -/
lemma standardPuncturedFacetIntersectionIntegralTotalCycleFiller_boundary
    (d n : ℕ) (I : Finset (Fin (d + 1)))
    (hI : I.Nonempty) (hproper : I ≠ Finset.univ)
    (z : AddCommGrpCat.of ℤ ⟶
      ((TopCat.toSSet.obj (TopCat.of
        (standardPuncturedFacetIntersectionSubspace d I))).chainComplex
          (AddCommGrpCat.of ℤ)).X (n + 1))
    (hz : z ≫
      ((TopCat.toSSet.obj (TopCat.of
        (standardPuncturedFacetIntersectionSubspace d I))).chainComplex
          (AddCommGrpCat.of ℤ)).d (n + 1) n = 0) :
    standardPuncturedFacetIntersectionIntegralTotalCycleFiller
        d n I hI hproper z ≫
      ((TopCat.toSSet.obj (TopCat.of
        (standardPuncturedFacetIntersectionSubspace d I))).chainComplex
          (AddCommGrpCat.of ℤ)).d (n + 2) (n + 1) = z := by
  rw [standardPuncturedFacetIntersectionIntegralTotalCycleFiller, dite_eq_left hz]
  exact Classical.choose_spec
    (exists_standardPuncturedFacetIntersection_integralCycleFiller
      d n I hI hproper z hz)

/-- 典范的局部无环载体棱柱，通过递归填充扣除所有面上的棱柱后
余下的差异链得到。 -/
def standardFacetCarrierPrism (d n : ℕ) :
    ∀ (x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
        (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet) _⦋n⦌),
      AddCommGrpCat.of ℤ ⟶
        ((TopCat.toSSet.obj (TopCat.of
          (standardPuncturedFacetIntersectionSubspace d
            (standardFacetCarrier d x)))).chainComplex
              (AddCommGrpCat.of ℤ)).X (n + 1) :=
  Nat.rec
    (fun x ↦ Classical.choose
        (exists_standardFacetCarrierIntersectionPrism_zero d x))
    (fun n previous =>
      fun x ↦
        standardPuncturedFacetIntersectionIntegralTotalCycleFiller
          d n (standardFacetCarrier d x)
          (standardFacetCarrier_nonempty d x)
          (standardFacetCarrier_ne_univ d x)
          (standardFacetCarrierIntersectionDiscrepancy d (n + 1) x -
            ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
              (previous
                  ((_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
                    (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd
                      (standardPuncturedFacetCover d) : SSet).δ i x) ≫
                (SSet.chainComplexMap
                  (TopCat.toSSet.map
                    (standardPuncturedFacetIntersectionMapOfSubset d
                      (standardFacetCarrier_mono_delta d n i x)))
                  (AddCommGrpCat.of ℤ)).f (n + 1)))) n

@[simp]
lemma standardFacetCarrierPrism_zero
    (d : ℕ)
    (x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet) _⦋0⦌) :
    _root_.OAI.AlgebraicTopology.LocalHomology.PuncturedEuclidean.Singular.standardFacetCarrierPrism d 0 x =
      Classical.choose
        (exists_standardFacetCarrierIntersectionPrism_zero d x) :=
  by simp [_root_.OAI.AlgebraicTopology.LocalHomology.PuncturedEuclidean.Singular.standardFacetCarrierPrism]

/-- 后继次数上的棱柱由处处有定义的填充函数作用于局部余项得到。 -/
lemma standardFacetCarrierPrism_succ
    (d n : ℕ)
    (x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet) _⦋n + 1⦌) :
    _root_.OAI.AlgebraicTopology.LocalHomology.PuncturedEuclidean.Singular.standardFacetCarrierPrism d (n + 1) x =
      standardPuncturedFacetIntersectionIntegralTotalCycleFiller
        d n (standardFacetCarrier d x)
        (standardFacetCarrier_nonempty d x)
        (standardFacetCarrier_ne_univ d x)
        (standardFacetCarrierPrismResidual d
          (_root_.OAI.AlgebraicTopology.LocalHomology.PuncturedEuclidean.Singular.standardFacetCarrierPrism d) n x) := by
  simp [_root_.OAI.AlgebraicTopology.LocalHomology.PuncturedEuclidean.Singular.standardFacetCarrierPrism,
    standardFacetCarrierPrismResidual, standardFacetCarrierPrismFaces]

/-- 递归选取的局部棱柱在每个次数上都满足完整的无环载体
边界等式。 -/
lemma standardFacetCarrierPrism_equation (d n : ℕ) :
    StandardFacetCarrierPrismEquation d (_root_.OAI.AlgebraicTopology.LocalHomology.PuncturedEuclidean.Singular.standardFacetCarrierPrism d) n := by
  induction n with
  | zero =>
      intro x
      rw [standardFacetCarrierPrism_zero]
      exact (Classical.choose_spec
        (exists_standardFacetCarrierIntersectionPrism_zero d x)).symm
  | succ n ih =>
      intro x
      have hcycle := standardFacetCarrierPrismResidual_cycle_of_equation
        d (_root_.OAI.AlgebraicTopology.LocalHomology.PuncturedEuclidean.Singular.standardFacetCarrierPrism d) n ih x
      have hfill :=
        standardPuncturedFacetIntersectionIntegralTotalCycleFiller_boundary
          d n (standardFacetCarrier d x)
          (standardFacetCarrier_nonempty d x)
          (standardFacetCarrier_ne_univ d x)
          (standardFacetCarrierPrismResidual d
            (_root_.OAI.AlgebraicTopology.LocalHomology.PuncturedEuclidean.Singular.standardFacetCarrierPrism d) n x) hcycle
      rw [standardFacetCarrierPrism_succ, hfill, standardFacetCarrierPrismResidual]
      abel

/-- 升次的载体棱柱族，对不相邻的次数用零延拓。 -/
def standardFacetCarrierPrismHom (d i j : ℕ) :
    (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.CoverSmallIntegralSingularChainComplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d)).X i ⟶
    ((TopCat.toSSet.obj (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd).chainComplex
      (AddCommGrpCat.of ℤ)).X j :=
  if h : j = i + 1 then by
    subst j
    exact standardFacetCarrierPrismComponent d
      (_root_.OAI.AlgebraicTopology.LocalHomology.PuncturedEuclidean.Singular.standardFacetCarrierPrism d) i
  else 0

@[simp]
lemma standardFacetCarrierPrismHom_succ (d i : ℕ) :
    standardFacetCarrierPrismHom d i (i + 1) =
      standardFacetCarrierPrismComponent d
        (_root_.OAI.AlgebraicTopology.LocalHomology.PuncturedEuclidean.Singular.standardFacetCarrierPrism d) i := by
  simp [standardFacetCarrierPrismHom]

/-- 环境空间中的载体差异算子在整数系数下与零映射链同伦。 -/
def standardFacetCarrierDiscrepancyIntegralHomotopy (d : ℕ) :
    Homotopy (standardFacetCarrierDiscrepancyChainMap d) 0 where
  hom := standardFacetCarrierPrismHom d
  zero i j hij := by
    rw [standardFacetCarrierPrismHom]
    split_ifs with h
    · exact absurd h.symm hij
    · rfl
  comm i := by
    cases i with
    | zero =>
        rw [Homotopy.dNext_zero_chainComplex,
          Homotopy.prevD_chainComplex]
        simp only [standardFacetCarrierPrismHom_succ,
          HomologicalComplex.zero_f, add_zero, zero_add]
        exact standardFacetCarrierPrismComponent_boundary_zero d
          (_root_.OAI.AlgebraicTopology.LocalHomology.PuncturedEuclidean.Singular.standardFacetCarrierPrism d)
          (standardFacetCarrierPrism_equation d 0)
    | succ n =>
        rw [Homotopy.dNext_succ_chainComplex,
          Homotopy.prevD_chainComplex]
        simp only [standardFacetCarrierPrismHom_succ,
          HomologicalComplex.zero_f, add_zero]
        exact standardFacetCarrierPrismComponent_boundary_succ d
          (_root_.OAI.AlgebraicTopology.LocalHomology.PuncturedEuclidean.Singular.standardFacetCarrierPrism d) n
          (standardFacetCarrierPrism_equation d (n + 1))

/-- 无环载体同伦的有理化。 -/
def standardFacetCarrierDiscrepancyRationalHomotopy (d : ℕ) :
    Homotopy
      (_root_.OAI.AlgebraicTopology.Singular.ExcisionField.rationalizeSimplicialChainMap
        (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
          (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet)
        (TopCat.toSSet.obj (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd)
        (standardFacetCarrierDiscrepancyChainMap d)) 0 :=
  (_root_.OAI.AlgebraicTopology.Singular.ExcisionField.rationalizeSimplicialChainHomotopy
    (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet)
    (TopCat.toSSet.obj (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd)
    (standardFacetCarrierDiscrepancyIntegralHomotopy d)).trans
      (Homotopy.ofEq (_root_.OAI.AlgebraicTopology.Singular.ExcisionField.rationalizeSimplicialChainMap_zero
        (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
          (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet)
        (TopCat.toSSet.obj (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd)))

/-- 整数系数的仿射边界链映射。 -/
def standardAffineBoundaryIntegralChainMap (d : ℕ) :
    ((∂Δ[d] : SSet.{0}).chainComplex (AddCommGrpCat.of ℤ)) ⟶
      (TopCat.toSSet.obj (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd).chainComplex
        (AddCommGrpCat.of ℤ) :=
  SSet.chainComplexMap (_root_.OAI.AlgebraicTopology.LocalHomology.SphereAffineBoundary.Singular.standardAffineBoundarySimplicialMap d)
    (AddCommGrpCat.of ℤ)

/-- 在从属于面覆盖的单纯集上先作重心细分，再取末顶点。 -/
def standardFacetSmallBarycentricLastVertexIntegralChainMap (d : ℕ) :
    _root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.CoverSmallIntegralSingularChainComplex
        (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) ⟶
      _root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.CoverSmallIntegralSingularChainComplex
        (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) :=
  _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricOuterFaces.barycentricSubdivisionChainMapCanonical
      (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
        (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet) ≫
    _root_.OAI.AlgebraicTopology.Singular.SubdivisionBasic.subdivisionLastVertexChainMap
      (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
        (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet)

lemma standardFacetCarrierAffineIntersectionMap_comp_ambientInclusion
    (d n : ℕ)
    (x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet) _⦋n⦌) :
    standardFacetCarrierAffineIntersectionMap d x ≫
        TopCat.toSSet.map
          (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.topologicalSubsetInclusion (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd
            (standardPuncturedFacetIntersectionSubspace d
              (standardFacetCarrier d x))) =
      standardFacetCarrierBoundarySimplexMap d x ≫
        _root_.OAI.AlgebraicTopology.LocalHomology.SphereAffineBoundary.Singular.standardAffineBoundarySimplicialMap d := rfl

set_option backward.isDefEq.respectTransparency false in
lemma standardFacetCarrierSourceSubdivisionIntersectionMap_comp_ambientInclusion
    (d n : ℕ)
    (x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet) _⦋n⦌) :
    standardFacetCarrierSourceSubdivisionIntersectionMap d x ≫
        TopCat.toSSet.map
          (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.topologicalSubsetInclusion (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd
            (standardPuncturedFacetIntersectionSubspace d
              (standardFacetCarrier d x))) =
      _root_.OAI.AlgebraicTopology.Singular.SubdivisionBasic.simplexSubdivisionLastVertex.app (SimplexCategory.mk n) ≫
        SSet.yonedaEquiv.symm x.1 := rfl

set_option backward.isDefEq.respectTransparency false in
/-- 将细分、取末顶点和 `x` 所代表的单纯形依次复合，无论在从属于覆盖的
单纯集中进行，还是直接在环境奇异单纯集中进行，所得映射相同。 -/
lemma standardFacetSmall_subdivision_to_source
    (d n : ℕ)
    (x : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet) _⦋n⦌) :
    SSet.stdSimplex.sdIso.inv.app (SimplexCategory.mk n) ≫
        SSet.sd.map (SSet.yonedaEquiv.symm x) ≫
        _root_.OAI.AlgebraicTopology.Singular.SubdivisionBasic.subdivisionLastVertex.app
          (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
            (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet) ≫
        (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
          (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d)).ι =
      _root_.OAI.AlgebraicTopology.Singular.SubdivisionBasic.simplexSubdivisionLastVertex.app (SimplexCategory.mk n) ≫
        SSet.yonedaEquiv.symm x.1 := by
  let K : SSet.{0} := _root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
    (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d)
  let inc : K ⟶ TopCat.toSSet.obj (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd :=
    (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d)).ι
  have hy : SSet.yonedaEquiv.symm x ≫ inc = SSet.yonedaEquiv.symm x.1 :=
    SSet.yonedaEquiv_symm_comp x
      (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
        (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d)).ι
  have hnatInc : _root_.OAI.AlgebraicTopology.Singular.SubdivisionBasic.subdivisionLastVertex.app K ≫ inc =
      SSet.sd.map inc ≫ _root_.OAI.AlgebraicTopology.Singular.SubdivisionBasic.subdivisionLastVertex.app
        (TopCat.toSSet.obj (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd) :=
    (_root_.OAI.AlgebraicTopology.Singular.SubdivisionBasic.subdivisionLastVertex.naturality inc).symm
  have hnatSimplex :
      SSet.sd.map (SSet.yonedaEquiv.symm x.1) ≫
          _root_.OAI.AlgebraicTopology.Singular.SubdivisionBasic.subdivisionLastVertex.app
            (TopCat.toSSet.obj (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd) =
        _root_.OAI.AlgebraicTopology.Singular.SubdivisionBasic.subdivisionLastVertex.app (Δ[n] : SSet.{0}) ≫
          SSet.yonedaEquiv.symm x.1 :=
    _root_.OAI.AlgebraicTopology.Singular.SubdivisionBasic.subdivisionLastVertex.naturality (SSet.yonedaEquiv.symm x.1)
  let A := SSet.stdSimplex.sdIso.inv.app (SimplexCategory.mk n)
  let B := SSet.sd.map (SSet.yonedaEquiv.symm x)
  let L := _root_.OAI.AlgebraicTopology.Singular.SubdivisionBasic.subdivisionLastVertex.app K
  calc
    ((A ≫ B) ≫ L) ≫ inc = (A ≫ B) ≫ (L ≫ inc) :=
      Category.assoc _ _ _
    _ = (A ≫ B) ≫
        (SSet.sd.map inc ≫ _root_.OAI.AlgebraicTopology.Singular.SubdivisionBasic.subdivisionLastVertex.app
          (TopCat.toSSet.obj (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd)) := by rw [hnatInc]
    _ = A ≫ ((B ≫ SSet.sd.map inc) ≫
        _root_.OAI.AlgebraicTopology.Singular.SubdivisionBasic.subdivisionLastVertex.app
          (TopCat.toSSet.obj (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd)) := by
      simp only [Category.assoc]
    _ = A ≫ (SSet.sd.map (SSet.yonedaEquiv.symm x ≫ inc) ≫
        _root_.OAI.AlgebraicTopology.Singular.SubdivisionBasic.subdivisionLastVertex.app
          (TopCat.toSSet.obj (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd)) := by
      rw [SSet.sd.map_comp]
    _ = A ≫ (SSet.sd.map (SSet.yonedaEquiv.symm x.1) ≫
        _root_.OAI.AlgebraicTopology.Singular.SubdivisionBasic.subdivisionLastVertex.app
          (TopCat.toSSet.obj (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd)) := by rw [hy]
    _ = A ≫ (_root_.OAI.AlgebraicTopology.Singular.SubdivisionBasic.subdivisionLastVertex.app (Δ[n] : SSet.{0}) ≫
        SSet.yonedaEquiv.symm x.1) := by rw [hnatSimplex]
    _ = (A ≫ _root_.OAI.AlgebraicTopology.Singular.SubdivisionBasic.subdivisionLastVertex.app (Δ[n] : SSet.{0})) ≫
        SSet.yonedaEquiv.symm x.1 := (Category.assoc _ _ _).symm
    _ = _ := by
      rw [_root_.OAI.AlgebraicTopology.Singular.SubdivisionBasic.subdivisionLastVertex_standardSimplex]

set_option backward.isDefEq.respectTransparency false in
lemma standardFacetCarrierDiscrepancyChainMap_eq (d : ℕ) :
    standardFacetCarrierDiscrepancyChainMap d =
      (standardFacetCarrierChainMap d ≫
          standardAffineBoundaryIntegralChainMap d :
        _root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.CoverSmallIntegralSingularChainComplex
            (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) ⟶
          _root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.IntegralSingularChainComplexObj (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd) -
        standardFacetSmallBarycentricLastVertexIntegralChainMap d ≫
          _root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallIntegralSingularChainInclusion
            (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
    (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd
      (standardPuncturedFacetCover d) : SSet).chainComplex_hom_ext
  intro x
  simp only [HomologicalComplex.sub_f_apply, HomologicalComplex.comp_f]
  rw [standardFacetCarrierDiscrepancyChainMap_f,
    iota_standardFacetCarrierDiscrepancyComponent,
    standardFacetCarrierDiscrepancySimplexChain,
    standardFacetCarrierIntersectionDiscrepancy,
    Preadditive.sub_comp, Preadditive.comp_sub]
  apply congrArg₂ (fun a b ↦ a - b)
  · rw [← Category.assoc, standardFacetCarrierChainMap_f,
      iota_standardFacetCarrierComponent, standardFacetCarrierSimplexChain]
    simp only [Category.assoc]
    have hmap := ((SSet.chainComplexFunctor AddCommGrpCat).obj (AddCommGrpCat.of ℤ)).congr_map
      (standardFacetCarrierAffineIntersectionMap_comp_ambientInclusion d n x)
    rw [Functor.map_comp, Functor.map_comp] at hmap
    exact congrArg (fun k ↦ _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.subdividedSimplexFundamentalChain n ≫ k.f n) hmap
  · rw [← Category.assoc, standardFacetSmallBarycentricLastVertexIntegralChainMap,
      HomologicalComplex.comp_f, _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricOuterFaces.barycentricSubdivisionChainMapCanonical_f, ← Category.assoc,
      _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.iota_barycentricSubdivisionComponent, _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.barycentricSubdivisionSimplexChain,
      _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.subdividedStandardSimplexFundamentalChain]
    simp only [Category.assoc]
    let F := (SSet.chainComplexFunctor AddCommGrpCat).obj (AddCommGrpCat.of ℤ)
    have hleft := F.congr_map
      (standardFacetCarrierSourceSubdivisionIntersectionMap_comp_ambientInclusion d n x)
    have hright := F.congr_map
      (standardFacetSmall_subdivision_to_source d n x)
    rw [Functor.map_comp] at hleft
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp] at hright
    have htotal := hleft.trans hright.symm
    have hntotal := congrArg (fun k ↦ k.f n) htotal
    simp only [HomologicalComplex.comp_f] at hntotal
    unfold standardFacetCarrierIntersectionChainInclusion _root_.OAI.AlgebraicTopology.Singular.SubdivisionBasic.subdivisionLastVertexChainMap
      _root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallIntegralSingularChainInclusion
    dsimp only [F] at hntotal
    simpa only [Category.assoc] using
      congrArg (fun k ↦ _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.subdividedSimplexFundamentalChain n ≫ k) hntotal

lemma standardAffineBoundarySimplicialMap_range_le_coverSmall (d : ℕ) :
    SSet.Subcomplex.range (_root_.OAI.AlgebraicTopology.LocalHomology.SphereAffineBoundary.Singular.standardAffineBoundarySimplicialMap d) ≤
      _root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
        (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) := by
  rintro q _ ⟨y, rfl⟩
  obtain ⟨i, hi⟩ := (SSet.mem_boundary_iff_notMem_range y.1).mp y.2
  rw [_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.mem_coverSmallSingularSubcomplex_iff]
  exact ⟨i, (_root_.OAI.AlgebraicTopology.Singular.SubsetChains.singularSimplex_mem_range_subset
    (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d i) _).mpr
    (standardAffineBoundarySimplex_image_subset_facetCover d q.unop.len y i hi)⟩

/-- 将仿射边界的单纯映射通过从属于覆盖的奇异单纯形分解。 -/
def standardAffineBoundaryToFacetSmall (d : ℕ) :
    (∂Δ[d] : SSet.{0}) ⟶
      (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
        (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet) :=
  SSet.Subcomplex.lift (_root_.OAI.AlgebraicTopology.LocalHomology.SphereAffineBoundary.Singular.standardAffineBoundarySimplicialMap d)
    (standardAffineBoundarySimplicialMap_range_le_coverSmall d)

@[reassoc (attr := simp)]
lemma standardAffineBoundaryToFacetSmall_comp_inclusion (d : ℕ) :
    standardAffineBoundaryToFacetSmall d ≫
        (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
          (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d)).ι =
      _root_.OAI.AlgebraicTopology.LocalHomology.SphereAffineBoundary.Singular.standardAffineBoundarySimplicialMap d := rfl

lemma standardAffineBoundary_vertex_mem_facetCover_iff
    (d n : ℕ) (y : (∂Δ[d] : SSet.{0}) _⦋n⦌)
    (a : Fin (n + 1)) (i : Fin (d + 1)) :
    ((_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd.toSSetObjEquiv _
      ((_root_.OAI.AlgebraicTopology.LocalHomology.SphereAffineBoundary.Singular.standardAffineBoundarySimplicialMap d).app _ y))
        (Convexity.StdSimplex.single a) ∈ standardPuncturedFacetCover d i ↔
      i ≠ y.1 a := by
  change (∃ j : Fin (d + 1),
    standardExtendedCoordinate d i
        (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.standardAffineSimplex d (Convexity.StdSimplex.map y.1 (Convexity.StdSimplex.single a))) <
      standardExtendedCoordinate d j
        (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.standardAffineSimplex d (Convexity.StdSimplex.map y.1 (Convexity.StdSimplex.single a)))) ↔ _
  rw [Convexity.StdSimplex.map_single]
  simp only [standardExtendedCoordinate_standardAffineSimplex,
    sub_lt_sub_iff_right]
  constructor
  · rintro ⟨j, hj⟩ rfl
    have hle : (Convexity.StdSimplex.single (y.1 a) :
        Convexity.StdSimplex ℝ (Fin (d + 1))) j ≤ 1 :=
      Convexity.StdSimplex.weights_apply_le_one _ j
    have hone : (Convexity.StdSimplex.single (y.1 a) :
        Convexity.StdSimplex ℝ (Fin (d + 1))) (y.1 a) = 1 := by simp
    rw [hone] at hj
    exact (not_lt_of_ge hle) hj
  · intro h
    refine ⟨y.1 a, ?_⟩
    simp [Convexity.StdSimplex.single, h]

lemma standardAffineBoundarySmall_vertex_mem_facetCover_iff
    (d n : ℕ) (y : (∂Δ[d] : SSet.{0}) _⦋n⦌)
    (a : Fin (n + 1)) (i : Fin (d + 1)) :
    ((_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd.toSSetObjEquiv _
      ((standardAffineBoundaryToFacetSmall d).app _ y).1)
        (Convexity.StdSimplex.single a) ∈ standardPuncturedFacetCover d i ↔
      i ≠ y.1 a :=
  standardAffineBoundary_vertex_mem_facetCover_iff d n y a i

/-- 对仿射边界单纯形，其中一个面的补载体恰好是
该面的顶点集的像。 -/
lemma standardFacetComplementCarrier_affine (d n : ℕ)
    (y : (∂Δ[d] : SSet.{0}) _⦋n⦌)
    (A : NonemptyFiniteChains (ULift.{0} (Fin (n + 1)))) :
    standardFacetComplementCarrier d
        ((standardAffineBoundaryToFacetSmall d).app _ y) A =
      A.finset.image (fun a ↦ y.1 a.down) := by
  ext i
  simp only [standardFacetComplementCarrier, Finset.mem_compl,
    standardFacetCarrierAtFace, Finset.mem_filter, Finset.mem_univ, true_and,
    standardAffineBoundarySmall_vertex_mem_facetCover_iff,
    Finset.mem_image]
  constructor
  · intro h
    by_contra hnot
    exact h fun a ha hai ↦ hnot ⟨a, ha, hai.symm⟩
  · rintro ⟨a, ha, rfl⟩ h
    exact h a ha rfl

lemma standardFacetComplementCarrierMax_affine (d n : ℕ)
    (y : (∂Δ[d] : SSet.{0}) _⦋n⦌)
    (A : NonemptyFiniteChains (ULift.{0} (Fin (n + 1)))) :
    standardFacetComplementCarrierMax d
        ((standardAffineBoundaryToFacetSmall d).app _ y) A =
      y.1 (A.finset.max' A.nonempty).down := by
  have hcarrier := standardFacetComplementCarrier_affine d n y A
  apply le_antisymm
  · apply Finset.max'_le
    intro j hj
    rw [hcarrier, Finset.mem_image] at hj
    obtain ⟨a, ha, rfl⟩ := hj
    have haDown : a.down ≤ (A.finset.max' A.nonempty).down := Finset.le_max' A.finset a ha
    exact (SSet.stdSimplex.objEquiv y.1).toOrderHom.monotone haDown
  · apply Finset.le_max'
    rw [hcarrier]
    exact Finset.mem_image.mpr
      ⟨A.finset.max' A.nonempty, Finset.max'_mem _ _, rfl⟩

lemma standardFacetCarrierSimplexMap_affine (d n : ℕ)
    (y : (∂Δ[d] : SSet.{0}) _⦋n⦌) :
    standardFacetCarrierSimplexMap d
        ((standardAffineBoundaryToFacetSmall d).app _ y) =
      _root_.OAI.AlgebraicTopology.Singular.SubdivisionBasic.simplexSubdivisionLastVertex.app (SimplexCategory.mk n) ≫
        SSet.yonedaEquiv.symm y.1 := by
  ext q F
  apply SSet.stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext r
  let A : NonemptyFiniteChains (ULift.{0} (Fin (n + 1))) := F.obj r
  change standardFacetComplementCarrierMax d
      ((standardAffineBoundaryToFacetSmall d).app _ y) A =
    y.1 (_root_.OAI.AlgebraicTopology.Singular.SubdivisionBasic.nonemptyFiniteChainMaximum
      (ULift.{0} (Fin (n + 1))) A).down
  exact standardFacetComplementCarrierMax_affine d n y A

lemma standardFacetCarrierBoundarySimplexMap_affine (d n : ℕ)
    (y : (∂Δ[d] : SSet.{0}) _⦋n⦌) :
    standardFacetCarrierBoundarySimplexMap d
        ((standardAffineBoundaryToFacetSmall d).app _ y) =
      _root_.OAI.AlgebraicTopology.Singular.SubdivisionBasic.simplexSubdivisionLastVertex.app (SimplexCategory.mk n) ≫
        SSet.yonedaEquiv.symm y := by
  apply (cancel_mono (∂Δ[d]).ι).mp
  rw [standardFacetCarrierBoundarySimplexMap_comp_inclusion,
    standardFacetCarrierSimplexMap_affine, Category.assoc]
  have hy : SSet.yonedaEquiv.symm y ≫ (∂Δ[d]).ι =
      SSet.yonedaEquiv.symm y.1 :=
    SSet.yonedaEquiv_symm_comp y (∂Δ[d]).ι
  rw [hy]

lemma standardSubdivisionToCarrierBoundary_affine (d n : ℕ)
    (y : (∂Δ[d] : SSet.{0}) _⦋n⦌) :
    SSet.stdSimplex.sdIso.inv.app (SimplexCategory.mk n) ≫
        SSet.sd.map (SSet.yonedaEquiv.symm y) ≫
        _root_.OAI.AlgebraicTopology.Singular.SubdivisionBasic.subdivisionLastVertex.app (∂Δ[d] : SSet.{0}) =
      standardFacetCarrierBoundarySimplexMap d
        ((standardAffineBoundaryToFacetSmall d).app _ y) := by
  rw [standardFacetCarrierBoundarySimplexMap_affine, _root_.OAI.AlgebraicTopology.Singular.SubdivisionBasic.subdivisionLastVertex.naturality,
    ← Category.assoc, _root_.OAI.AlgebraicTopology.Singular.SubdivisionBasic.subdivisionLastVertex_standardSimplex]
  rfl

/-- 在每个仿射单纯形上，细分后应用载体映射，得到的就是单纯边界上
通常的先细分再取末顶点的自映射。 -/
lemma standardFacetCarrierSimplexChain_affine (d n : ℕ)
    (y : (∂Δ[d] : SSet.{0}) _⦋n⦌) :
    standardFacetCarrierSimplexChain d n
        ((standardAffineBoundaryToFacetSmall d).app _ y) =
      (∂Δ[d] : SSet.{0}).ιChainComplex y ≫
        (_root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricOuterFaces.barycentricSubdivisionChainMapCanonical (∂Δ[d] : SSet.{0}) ≫
          _root_.OAI.AlgebraicTopology.Singular.SubdivisionBasic.subdivisionLastVertexChainMap (∂Δ[d] : SSet.{0})).f n := by
  rw [standardFacetCarrierSimplexChain]
  simp only [HomologicalComplex.comp_f]
  rw [← Category.assoc, _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricOuterFaces.barycentricSubdivisionChainMapCanonical_f,
    _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.iota_barycentricSubdivisionComponent, _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.barycentricSubdivisionSimplexChain,
    _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.subdividedStandardSimplexFundamentalChain]
  simp only [Category.assoc]
  congr 1
  have hmap := ((SSet.chainComplexFunctor AddCommGrpCat).obj (AddCommGrpCat.of ℤ)).congr_map
    (standardSubdivisionToCarrierBoundary_affine d n y)
  rw [Functor.map_comp, Functor.map_comp] at hmap
  exact congrArg (fun f ↦ f.f n) hmap.symm

lemma standardAffineSmall_comp_standardFacetCarrierChainMap (d : ℕ) :
    SSet.chainComplexMap (standardAffineBoundaryToFacetSmall d)
        (AddCommGrpCat.of ℤ) ≫
      standardFacetCarrierChainMap d =
    _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricOuterFaces.barycentricSubdivisionChainMapCanonical (∂Δ[d] : SSet.{0}) ≫
      _root_.OAI.AlgebraicTopology.Singular.SubdivisionBasic.subdivisionLastVertexChainMap (∂Δ[d] : SSet.{0}) := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply (∂Δ[d] : SSet.{0}).chainComplex_hom_ext
  intro y
  simp only [HomologicalComplex.comp_f]
  rw [← Category.assoc, SSet.ι_chainComplexMap_f, standardFacetCarrierChainMap_f,
    iota_standardFacetCarrierComponent]
  exact standardFacetCarrierSimplexChain_affine d n y

/-- 有理化后的载体链映射。 -/
def standardFacetCarrierRationalChainMap (d : ℕ) :
    _root_.OAI.AlgebraicTopology.Singular.ExcisionField.CoverSmallRationalSingularChainComplex
        (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) ⟶
      ((∂Δ[d] : SSet.{0}).chainComplex (ModuleCat.of ℚ ℚ)) :=
  _root_.OAI.AlgebraicTopology.Singular.ExcisionField.rationalizeSimplicialChainMap
    (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet)
    (∂Δ[d] : SSet.{0}) (standardFacetCarrierChainMap d)

/-- 有理系数下先细分再取末顶点的自映射。 -/
def standardBarycentricLastVertexRationalChainMap (d : ℕ) :
    ((∂Δ[d] : SSet.{0}).chainComplex (ModuleCat.of ℚ ℚ)) ⟶
      ((∂Δ[d] : SSet.{0}).chainComplex (ModuleCat.of ℚ ℚ)) :=
  _root_.OAI.AlgebraicTopology.Singular.ExcisionField.rationalizeSimplicialChainMap (∂Δ[d] : SSet.{0}) (∂Δ[d] : SSet.{0})
    (_root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricOuterFaces.barycentricSubdivisionChainMapCanonical (∂Δ[d] : SSet.{0}) ≫
      _root_.OAI.AlgebraicTopology.Singular.SubdivisionBasic.subdivisionLastVertexChainMap (∂Δ[d] : SSet.{0}))

/-- 有理系数下先细分再取末顶点的自映射与恒等映射链同伦。 -/
def standardBarycentricLastVertexRationalHomotopy (d : ℕ) :
    Homotopy (standardBarycentricLastVertexRationalChainMap d) (𝟙 _) :=
  (_root_.OAI.AlgebraicTopology.Singular.ExcisionField.rationalizeSimplicialChainHomotopy (∂Δ[d] : SSet.{0}) (∂Δ[d] : SSet.{0})
    (_root_.OAI.AlgebraicTopology.Singular.StandardSimplexCone.barycentricSubdivisionLastVertexHomotopyCanonical (∂Δ[d] : SSet.{0}))).trans
      (Homotopy.ofEq (_root_.OAI.AlgebraicTopology.Singular.ExcisionField.rationalizeSimplicialChainMap_id (∂Δ[d] : SSet.{0})))

lemma standardAffineSmallRational_comp_standardFacetCarrierRationalChainMap (d : ℕ) :
    SSet.chainComplexMap (standardAffineBoundaryToFacetSmall d)
        (ModuleCat.of ℚ ℚ) ≫
      standardFacetCarrierRationalChainMap d =
    standardBarycentricLastVertexRationalChainMap d := by
  rw [← _root_.OAI.AlgebraicTopology.Singular.ExcisionField.rationalizeSimplicialChainMap_chainComplexMap]
  unfold standardFacetCarrierRationalChainMap
  rw [← _root_.OAI.AlgebraicTopology.Singular.ExcisionField.rationalizeSimplicialChainMap_comp, standardAffineSmall_comp_standardFacetCarrierChainMap]
  rfl

lemma standardAffineBoundaryChainMap_factor_facetSmall (d : ℕ) :
    SSet.chainComplexMap (standardAffineBoundaryToFacetSmall d)
        (ModuleCat.of ℚ ℚ) ≫
      _root_.OAI.AlgebraicTopology.Singular.ExcisionField.coverSmallRationalSingularChainInclusion
        (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) =
    _root_.OAI.AlgebraicTopology.LocalHomology.SphereAffineBoundary.Singular.standardAffineBoundaryChainMap d := by
  change SSet.chainComplexMap (standardAffineBoundaryToFacetSmall d)
      (ModuleCat.of ℚ ℚ) ≫
    SSet.chainComplexMap
      (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
        (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d)).ι
      (ModuleCat.of ℚ ℚ) =
    SSet.chainComplexMap (_root_.OAI.AlgebraicTopology.LocalHomology.SphereAffineBoundary.Singular.standardAffineBoundarySimplicialMap d)
      (ModuleCat.of ℚ ℚ)
  rw [← Functor.map_comp, standardAffineBoundaryToFacetSmall_comp_inclusion]

/-- 有理化保持整数系数单纯链映射的减法。 -/
lemma rationalizeSimplicialChainMap_sub
    (X Y : SSet.{0})
    (f g : X.chainComplex (AddCommGrpCat.of ℤ) ⟶
      Y.chainComplex (AddCommGrpCat.of ℤ)) :
    _root_.OAI.AlgebraicTopology.Singular.ExcisionField.rationalizeSimplicialChainMap X Y (f - g) =
      _root_.OAI.AlgebraicTopology.Singular.ExcisionField.rationalizeSimplicialChainMap X Y f -
        _root_.OAI.AlgebraicTopology.Singular.ExcisionField.rationalizeSimplicialChainMap X Y g := by
  apply HomologicalComplex.hom_ext
  intro n
  simp only [_root_.OAI.AlgebraicTopology.Singular.ExcisionField.rationalizeSimplicialChainMap_f,
    sub_eq_add_neg,
    _root_.OAI.AlgebraicTopology.Singular.ExcisionField.rationalizeSimplicialChainComponent_add,
    _root_.OAI.AlgebraicTopology.Singular.ExcisionField.rationalizeSimplicialChainComponent_neg,
    HomologicalComplex.add_f_apply, HomologicalComplex.neg_f_apply]

/-- 在从属于面覆盖的单纯集上，以有理数为系数先作细分再取末顶点。 -/
def standardFacetSmallBarycentricLastVertexRationalChainMap (d : ℕ) :
    _root_.OAI.AlgebraicTopology.Singular.ExcisionField.CoverSmallRationalSingularChainComplex
        (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) ⟶
      _root_.OAI.AlgebraicTopology.Singular.ExcisionField.CoverSmallRationalSingularChainComplex
        (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) :=
  _root_.OAI.AlgebraicTopology.Singular.ExcisionField.rationalizeSimplicialChainMap
    (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet)
    (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet)
    (standardFacetSmallBarycentricLastVertexIntegralChainMap d)

/-- 有理化后的载体差异算子等于先应用载体映射再作仿射
实现的复合映射，减去先细分再取末顶点再作小链包含的复合映射。 -/
lemma standardFacetCarrierDiscrepancyRationalChainMap_eq (d : ℕ) :
    _root_.OAI.AlgebraicTopology.Singular.ExcisionField.rationalizeSimplicialChainMap
        (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
          (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet)
        (TopCat.toSSet.obj (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd)
        (standardFacetCarrierDiscrepancyChainMap d) =
      standardFacetCarrierRationalChainMap d ≫
          _root_.OAI.AlgebraicTopology.LocalHomology.SphereAffineBoundary.Singular.standardAffineBoundaryChainMap d -
        standardFacetSmallBarycentricLastVertexRationalChainMap d ≫
          _root_.OAI.AlgebraicTopology.Singular.ExcisionField.coverSmallRationalSingularChainInclusion
            (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) := by
  rw [standardFacetCarrierDiscrepancyChainMap_eq]
  calc
    _ = _root_.OAI.AlgebraicTopology.Singular.ExcisionField.rationalizeSimplicialChainMap
          (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
            (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet)
          (TopCat.toSSet.obj (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd)
          (standardFacetCarrierChainMap d ≫
            standardAffineBoundaryIntegralChainMap d) -
        _root_.OAI.AlgebraicTopology.Singular.ExcisionField.rationalizeSimplicialChainMap
          (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
            (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet)
          (TopCat.toSSet.obj (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd)
          (standardFacetSmallBarycentricLastVertexIntegralChainMap d ≫
            _root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallIntegralSingularChainInclusion
              (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd
              (standardPuncturedFacetCover d)) :=
      rationalizeSimplicialChainMap_sub _ _ _ _
    _ = _ := by
      apply congrArg₂ (fun f g ↦ f - g)
      · rw [_root_.OAI.AlgebraicTopology.Singular.ExcisionField.rationalizeSimplicialChainMap_comp]
        unfold standardFacetCarrierRationalChainMap standardAffineBoundaryIntegralChainMap
          _root_.OAI.AlgebraicTopology.LocalHomology.SphereAffineBoundary.Singular.standardAffineBoundaryChainMap
        rw [_root_.OAI.AlgebraicTopology.Singular.ExcisionField.rationalizeSimplicialChainMap_chainComplexMap]
      · unfold _root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallIntegralSingularChainInclusion
        rw [_root_.OAI.AlgebraicTopology.Singular.ExcisionField.rationalizeSimplicialChainMap_comp]
        unfold standardFacetSmallBarycentricLastVertexRationalChainMap
          _root_.OAI.AlgebraicTopology.Singular.ExcisionField.coverSmallRationalSingularChainInclusion
        rw [_root_.OAI.AlgebraicTopology.Singular.ExcisionField.rationalizeSimplicialChainMap_chainComplexMap]

/-- 在从属于面覆盖的有理系数小链上，先细分再取末顶点与
恒等映射同伦。 -/
def standardFacetSmallBarycentricLastVertexRationalHomotopy (d : ℕ) :
    Homotopy (standardFacetSmallBarycentricLastVertexRationalChainMap d) ( 𝟙 _) :=
  (_root_.OAI.AlgebraicTopology.Singular.ExcisionField.rationalizeSimplicialChainHomotopy
    (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet)
    (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet)
    (_root_.OAI.AlgebraicTopology.Singular.StandardSimplexCone.barycentricSubdivisionLastVertexHomotopyCanonical
      (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
        (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet))).trans
    (Homotopy.ofEq (_root_.OAI.AlgebraicTopology.Singular.ExcisionField.rationalizeSimplicialChainMap_id
      (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex
        (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d) : SSet)))

/-- 先应用有理系数载体映射再作仿射实现，与从属于面覆盖的
有理系数小链的包含映射同伦。 -/
def standardFacetCarrierAffineRationalHomotopy (d : ℕ) :
    Homotopy
      (standardFacetCarrierRationalChainMap d ≫
        _root_.OAI.AlgebraicTopology.LocalHomology.SphereAffineBoundary.Singular.standardAffineBoundaryChainMap d)
      (_root_.OAI.AlgebraicTopology.Singular.ExcisionField.coverSmallRationalSingularChainInclusion
        (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d)) :=
  let C := standardFacetCarrierRationalChainMap d ≫
    _root_.OAI.AlgebraicTopology.LocalHomology.SphereAffineBoundary.Singular.standardAffineBoundaryChainMap d
  let B := standardFacetSmallBarycentricLastVertexRationalChainMap d
  let I := _root_.OAI.AlgebraicTopology.Singular.ExcisionField.coverSmallRationalSingularChainInclusion
    (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d)
  have hnull : Homotopy (C - B ≫ I) 0 :=
    (Homotopy.ofEq
      (standardFacetCarrierDiscrepancyRationalChainMap_eq d).symm).trans
        (standardFacetCarrierDiscrepancyRationalHomotopy d)
  ((Homotopy.equivSubZero (f := C) (g := B ≫ I)).symm hnull).trans
    ((standardFacetSmallBarycentricLastVertexRationalHomotopy d).compRightId I)

/-- 仿射实现在链层面的左逆，先将链化为从属于面覆盖的
小链，再应用显式的载体映射得到。 -/
def standardAffineBoundaryChainRetraction (d : ℕ) :
    ((TopCat.toSSet.obj (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd).chainComplex
      (ModuleCat.of ℚ ℚ)) ⟶
    ((∂Δ[d] : SSet.{0}).chainComplex (ModuleCat.of ℚ ℚ)) :=
  (_root_.OAI.AlgebraicTopology.Singular.ExcisionField.coverSmallRationalChainHomotopyEquiv_of_openCover
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d)
      (isOpen_standardPuncturedFacetCover d)
      (iUnion_standardPuncturedFacetCover d)).inv ≫
    standardFacetCarrierRationalChainMap d

/-- 先作仿射实现再应用显式的载体收缩映射，与
恒等映射链同伦。 -/
def standardAffineBoundaryChainRetractionHomotopy (d : ℕ) :
    Homotopy
      (_root_.OAI.AlgebraicTopology.LocalHomology.SphereAffineBoundary.Singular.standardAffineBoundaryChainMap d ≫
        standardAffineBoundaryChainRetraction d)
      (𝟙 ((∂Δ[d] : SSet.{0}).chainComplex (ModuleCat.of ℚ ℚ))) :=
  let A := SSet.chainComplexMap (standardAffineBoundaryToFacetSmall d)
    (ModuleCat.of ℚ ℚ)
  let E := _root_.OAI.AlgebraicTopology.Singular.ExcisionField.coverSmallRationalChainHomotopyEquiv_of_openCover
    (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d)
    (isOpen_standardPuncturedFacetCover d)
    (iUnion_standardPuncturedFacetCover d)
  let C := standardFacetCarrierRationalChainMap d
  have hfac : _root_.OAI.AlgebraicTopology.LocalHomology.SphereAffineBoundary.Singular.standardAffineBoundaryChainMap d = A ≫ E.hom := by
    rw [_root_.OAI.AlgebraicTopology.Singular.ExcisionField.coverSmallRationalChainHomotopyEquiv_of_openCover_hom]
    exact (standardAffineBoundaryChainMap_factor_facetSmall d).symm
  have hstart : _root_.OAI.AlgebraicTopology.LocalHomology.SphereAffineBoundary.Singular.standardAffineBoundaryChainMap d ≫ (E.inv ≫ C) =
      (A ≫ (E.hom ≫ E.inv)) ≫ C := by
    rw [hfac]
    simp only [Category.assoc]
  have hsmall : Homotopy ((A ≫ (E.hom ≫ E.inv)) ≫ C)
      ((A ≫ 𝟙 _) ≫ C) :=
    (E.homotopyHomInvId.compLeft A).compRight C
  have hunit : (A ≫ 𝟙 _) ≫ C = A ≫ C := by simp
  have hcarrier : A ≫ C = standardBarycentricLastVertexRationalChainMap d :=
    standardAffineSmallRational_comp_standardFacetCarrierRationalChainMap d
  (Homotopy.ofEq hstart).trans <| hsmall.trans <|
    (Homotopy.ofEq hunit).trans <| (Homotopy.ofEq hcarrier).trans <|
      standardBarycentricLastVertexRationalHomotopy d

/-- 先应用显式的载体收缩映射再作仿射实现，与
去心空间的有理系数链上的恒等映射链同伦。 -/
def standardAffineBoundaryChainCoretractionHomotopy (d : ℕ) :
    Homotopy
      (standardAffineBoundaryChainRetraction d ≫
        _root_.OAI.AlgebraicTopology.LocalHomology.SphereAffineBoundary.Singular.standardAffineBoundaryChainMap d)
      (𝟙 ((TopCat.toSSet.obj (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd).chainComplex
        (ModuleCat.of ℚ ℚ))) :=
  let E := _root_.OAI.AlgebraicTopology.Singular.ExcisionField.coverSmallRationalChainHomotopyEquiv_of_openCover
    (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d)
    (isOpen_standardPuncturedFacetCover d)
    (iUnion_standardPuncturedFacetCover d)
  let C := standardFacetCarrierRationalChainMap d
  let A := _root_.OAI.AlgebraicTopology.LocalHomology.SphereAffineBoundary.Singular.standardAffineBoundaryChainMap d
  let I := _root_.OAI.AlgebraicTopology.Singular.ExcisionField.coverSmallRationalSingularChainInclusion
    (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d)
  have hE : E.hom = I :=
    _root_.OAI.AlgebraicTopology.Singular.ExcisionField.coverSmallRationalChainHomotopyEquiv_of_openCover_hom
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd (standardPuncturedFacetCover d)
      (isOpen_standardPuncturedFacetCover d)
      (iUnion_standardPuncturedFacetCover d)
  have hcarrier : Homotopy (C ≫ A) E.hom :=
    (standardFacetCarrierAffineRationalHomotopy d).trans
      (Homotopy.ofEq hE.symm)
  have hfull : Homotopy (E.inv ≫ (C ≫ A)) (𝟙 _) :=
    (hcarrier.compLeft E.inv).trans E.homotopyInvHomId
  (Homotopy.ofEq (Category.assoc E.inv C A)).trans hfull

/-- 标准单纯边界在去心欧氏空间中的仿射实现给出有理系数下的
链同伦等价。 -/
def standardAffineBoundaryChainHomotopyEquiv (d : ℕ) :
    HomotopyEquiv
      ((∂Δ[d] : SSet.{0}).chainComplex (ModuleCat.of ℚ ℚ))
      ((TopCat.toSSet.obj (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ d).snd).chainComplex
        (ModuleCat.of ℚ ℚ)) where
  hom := _root_.OAI.AlgebraicTopology.LocalHomology.SphereAffineBoundary.Singular.standardAffineBoundaryChainMap d
  inv := standardAffineBoundaryChainRetraction d
  homotopyHomInvId := standardAffineBoundaryChainRetractionHomotopy d
  homotopyInvHomId := standardAffineBoundaryChainCoretractionHomotopy d

/-- 标准单纯球面在去心欧氏空间中的仿射实现
在有理系数同调上诱导的映射。 -/
def standardAffineBoundaryHomologyMap (n : ℕ) :
    ((∂Δ[n + 2] : SSet.{0}).chainComplex
      (ModuleCat.of ℚ ℚ)).homology (n + 1) ⟶
    ((TopCat.toSSet.obj (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ (n + 2)).snd).chainComplex
      (ModuleCat.of ℚ ℚ)).homology (n + 1) :=
  HomologicalComplex.homologyMap
    (_root_.OAI.AlgebraicTopology.LocalHomology.SphereAffineBoundary.Singular.standardAffineBoundaryChainMap (n + 2)) (n + 1)

/-- 诱导出的回到单纯边界同调群的映射。 -/
def standardAffineBoundaryHomologyRetraction (n : ℕ) :
    ((TopCat.toSSet.obj (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ (n + 2)).snd).chainComplex
      (ModuleCat.of ℚ ℚ)).homology (n + 1) ⟶
    ((∂Δ[n + 2] : SSet.{0}).chainComplex
      (ModuleCat.of ℚ ℚ)).homology (n + 1) :=
  HomologicalComplex.homologyMap
    (standardAffineBoundaryChainRetraction (n + 2)) (n + 1)

lemma standardAffineBoundaryHomologyMap_comp_retraction (n : ℕ) :
    standardAffineBoundaryHomologyMap n ≫
        standardAffineBoundaryHomologyRetraction n = 𝟙 _ := by
  rw [standardAffineBoundaryHomologyMap,
    standardAffineBoundaryHomologyRetraction,
    ← HomologicalComplex.homologyMap_comp,
    (standardAffineBoundaryChainRetractionHomotopy (n + 2)).homologyMap_eq,
    HomologicalComplex.homologyMap_id]

/-- 仿射边界比较映射在有理系数同调上给出同构。 -/
noncomputable instance standardAffineBoundaryHomologyMap_isIso (n : ℕ) :
    IsIso (standardAffineBoundaryHomologyMap n) := by
  change IsIso (HomologicalComplex.homologyMap
    (standardAffineBoundaryChainHomotopyEquiv (n + 2)).hom (n + 1))
  exact ((standardAffineBoundaryChainHomotopyEquiv (n + 2)).toHomologyIso
    (n + 1)).isIso_hom

lemma standardAffineBoundaryHomologyMap_injective (n : ℕ) :
    Function.Injective (standardAffineBoundaryHomologyMap n).hom := by
  intro x y hxy
  have h := congrArg (standardAffineBoundaryHomologyRetraction n).hom hxy
  have hcomp := ConcreteCategory.congr_hom
    (standardAffineBoundaryHomologyMap_comp_retraction n)
  calc
    x = (standardAffineBoundaryHomologyRetraction n).hom
        ((standardAffineBoundaryHomologyMap n).hom x) := by
      simpa only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply]
        using (hcomp x).symm
    _ = (standardAffineBoundaryHomologyRetraction n).hom
        ((standardAffineBoundaryHomologyMap n).hom y) := h
    _ = y := by
      simpa only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply]
        using hcomp y

lemma standardPuncturedBoundaryCycle_inclusion' (n : ℕ) :
    _root_.OAI.AlgebraicTopology.LocalHomology.Euclidean.Singular.standardPuncturedBoundaryCycle n ≫
        ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.chainPairFunctor ℚ).obj
          (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ (n + 1))).left.iCycles n =
      _root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClassBoundary.Singular.standardSubspaceBoundaryChain n := by
  rw [_root_.OAI.AlgebraicTopology.LocalHomology.Euclidean.Singular.standardPuncturedBoundaryCycle, HomologicalComplex.liftCycles_i]

lemma standardPuncturedBoundaryCycle_direct_inclusion (n : ℕ) :
    _root_.OAI.AlgebraicTopology.LocalHomology.Euclidean.Singular.standardPuncturedBoundaryCycle n ≫
        ((TopCat.toSSet.obj (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ (n + 1)).snd).chainComplex
          (ModuleCat.of ℚ ℚ)).iCycles n =
      _root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClassBoundary.Singular.standardSubspaceBoundaryChain n :=
  standardPuncturedBoundaryCycle_inclusion' n

lemma standardSphereSimplicialBoundaryCycle_inclusion' (n : ℕ) :
    _root_.OAI.AlgebraicTopology.LocalHomology.SphereAffineBoundary.Singular.standardSphereSimplicialBoundaryCycle n ≫
        ((∂Δ[n + 2] : SSet.{0}).chainComplex
          (ModuleCat.of ℚ ℚ)).iCycles (n + 1) =
      _root_.OAI.AlgebraicTopology.LocalHomology.SphereAffineBoundary.Singular.standardSphereSimplicialBoundaryChain (n + 1) := by
  rw [_root_.OAI.AlgebraicTopology.LocalHomology.SphereAffineBoundary.Singular.standardSphereSimplicialBoundaryCycle,
    HomologicalComplex.liftCycles_i]

set_option backward.isDefEq.respectTransparency false in
/-- 单纯情形中各余维一面的交错和所成循环的仿射像，正是去心欧氏
空间中相应的交错和循环。 -/
lemma standardSphereSimplicialBoundaryCycle_affine (n : ℕ) :
    _root_.OAI.AlgebraicTopology.LocalHomology.SphereAffineBoundary.Singular.standardSphereSimplicialBoundaryCycle n ≫
        HomologicalComplex.cyclesMap
          (_root_.OAI.AlgebraicTopology.LocalHomology.SphereAffineBoundary.Singular.standardAffineBoundaryChainMap (n + 2)) (n + 1) =
      _root_.OAI.AlgebraicTopology.LocalHomology.Euclidean.Singular.standardPuncturedBoundaryCycle (n + 1) := by
  have hcycles :
      HomologicalComplex.cyclesMap
          (_root_.OAI.AlgebraicTopology.LocalHomology.SphereAffineBoundary.Singular.standardAffineBoundaryChainMap (n + 2)) (n + 1) ≫
        ((TopCat.toSSet.obj (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ (n + 2)).snd).chainComplex
          (ModuleCat.of ℚ ℚ)).iCycles (n + 1) =
      ((∂Δ[n + 2] : SSet.{0}).chainComplex
          (ModuleCat.of ℚ ℚ)).iCycles (n + 1) ≫
        (_root_.OAI.AlgebraicTopology.LocalHomology.SphereAffineBoundary.Singular.standardAffineBoundaryChainMap (n + 2)).f (n + 1) :=
    HomologicalComplex.cyclesMap_i (_root_.OAI.AlgebraicTopology.LocalHomology.SphereAffineBoundary.Singular.standardAffineBoundaryChainMap (n + 2)) (n + 1)
  apply (cancel_mono
    (((TopCat.toSSet.obj (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ (n + 2)).snd).chainComplex
      (ModuleCat.of ℚ ℚ)).iCycles (n + 1))).mp
  rw [Category.assoc, hcycles, standardPuncturedBoundaryCycle_direct_inclusion,
    ← Category.assoc, standardSphereSimplicialBoundaryCycle_inclusion']
  exact _root_.OAI.AlgebraicTopology.LocalHomology.SphereAffineBoundary.Singular.standardAffineBoundaryChainMap_standardSphereSimplicialBoundaryChain (n + 1)

set_option backward.isDefEq.respectTransparency false in
/-- 在同调上，仿射实现将已知的单纯球面生成元映为
去心欧氏空间中显式给出的边界类。 -/
lemma standardAffineBoundaryHomologyMap_standardSphereSimplicialBoundaryClass (n : ℕ) :
    (standardAffineBoundaryHomologyMap n).hom
        (_root_.OAI.AlgebraicTopology.LocalHomology.SphereAffineBoundary.Singular.standardSphereSimplicialBoundaryClass n) =
      _root_.OAI.AlgebraicTopology.LocalHomology.Euclidean.Singular.standardPuncturedBoundaryClass (n + 1) := by
  have hmor :
      _root_.OAI.AlgebraicTopology.LocalHomology.SphereAffineBoundary.Singular.standardSphereSimplicialBoundaryCycle n ≫
          ((∂Δ[n + 2] : SSet.{0}).chainComplex
            (ModuleCat.of ℚ ℚ)).homologyπ (n + 1) ≫
          standardAffineBoundaryHomologyMap n =
        _root_.OAI.AlgebraicTopology.LocalHomology.Euclidean.Singular.standardPuncturedBoundaryCycle (n + 1) ≫
          ((TopCat.toSSet.obj (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ (n + 2)).snd).chainComplex
            (ModuleCat.of ℚ ℚ)).homologyπ (n + 1) := by
    change _root_.OAI.AlgebraicTopology.LocalHomology.SphereAffineBoundary.Singular.standardSphereSimplicialBoundaryCycle n ≫
        ((∂Δ[n + 2] : SSet.{0}).chainComplex
          (ModuleCat.of ℚ ℚ)).homologyπ (n + 1) ≫
        HomologicalComplex.homologyMap
          (_root_.OAI.AlgebraicTopology.LocalHomology.SphereAffineBoundary.Singular.standardAffineBoundaryChainMap (n + 2)) (n + 1) = _
    rw [HomologicalComplex.homologyπ_naturality, ← Category.assoc,
      standardSphereSimplicialBoundaryCycle_affine]
  exact ConcreteCategory.congr_hom hmor 1

/-- 显式的仿射边界比较映射的单射性蕴含去心欧氏空间的
边界类非零。 -/
lemma standardPuncturedBoundaryClass_succ_ne_zero_of_affine_injective
    (n : ℕ) (h : Function.Injective (standardAffineBoundaryHomologyMap n).hom) :
    _root_.OAI.AlgebraicTopology.LocalHomology.Euclidean.Singular.standardPuncturedBoundaryClass (n + 1) ≠ 0 := by
  intro hz
  apply _root_.OAI.AlgebraicTopology.LocalHomology.SphereAffineBoundary.Singular.standardSphereSimplicialBoundaryClass_ne_zero n
  apply h
  rw [standardAffineBoundaryHomologyMap_standardSphereSimplicialBoundaryClass,
    hz, map_zero]
  rfl

/-- 各个次数上显式给出的带定向边界类均非零。 -/
lemma standardPuncturedBoundaryClass_succ_ne_zero (n : ℕ) :
    _root_.OAI.AlgebraicTopology.LocalHomology.Euclidean.Singular.standardPuncturedBoundaryClass (n + 1) ≠ 0 :=
  standardPuncturedBoundaryClass_succ_ne_zero_of_affine_injective n
    (standardAffineBoundaryHomologyMap_injective n)

/-- 若仿射边界比较映射是同构，则相应的显式去心空间同调类
生成最高维同调群。 -/
lemma span_standardPuncturedBoundaryClass_succ_eq_top_of_affine_isIso
    (n : ℕ) [IsIso (standardAffineBoundaryHomologyMap n)] :
    Submodule.span ℚ {_root_.OAI.AlgebraicTopology.LocalHomology.Euclidean.Singular.standardPuncturedBoundaryClass (n + 1)} = ⊤ := by
  let e := (asIso (standardAffineBoundaryHomologyMap n)).toLinearEquiv
  have he : e (_root_.OAI.AlgebraicTopology.LocalHomology.SphereAffineBoundary.Singular.standardSphereSimplicialBoundaryClass n) =
      _root_.OAI.AlgebraicTopology.LocalHomology.Euclidean.Singular.standardPuncturedBoundaryClass (n + 1) :=
    standardAffineBoundaryHomologyMap_standardSphereSimplicialBoundaryClass n
  have hmap :
      (Submodule.span ℚ {_root_.OAI.AlgebraicTopology.LocalHomology.SphereAffineBoundary.Singular.standardSphereSimplicialBoundaryClass n}).map e.toLinearMap =
        Submodule.span ℚ {_root_.OAI.AlgebraicTopology.LocalHomology.Euclidean.Singular.standardPuncturedBoundaryClass (n + 1)} := by
    rw [Submodule.map_span]
    simp [he]
    rfl
  have etop : (⊤ : Submodule ℚ _).map e.toLinearMap = ⊤ := by
    rw [Submodule.map_top]
    exact LinearMap.range_eq_top.mpr e.surjective
  rw [← hmap, _root_.OAI.AlgebraicTopology.LocalHomology.SphereAffineBoundary.Singular.span_standardSphereSimplicialBoundaryClass_eq_top, etop]
  rfl

/-- 显式给出的标准局部类在每个正维数上都非零。 -/
lemma standardLocalClass_ne_zero_of_pos (d : ℕ) (hd : 0 < d) :
    _root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.standardLocalClass ℚ d ≠ 0 := by
  cases d with
  | zero => lia
  | succ n =>
      cases n with
      | zero => exact _root_.OAI.AlgebraicTopology.LocalHomology.Euclidean.Singular.standardLocalClass_one_ne_zero
      | succ n =>
          rw [_root_.OAI.AlgebraicTopology.LocalHomology.Euclidean.Singular.standardLocalClass_succ_ne_zero_iff (n + 1) (by lia)]
          exact standardPuncturedBoundaryClass_succ_ne_zero n

/-- 在维数至少为二时，仿射边界诱导的同调同构使标准
相对局部类成为生成元。 -/
lemma span_standardLocalClass_add_two_eq_top_of_affine_isIso
    (n : ℕ) [IsIso (standardAffineBoundaryHomologyMap n)] :
    Submodule.span ℚ {_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.standardLocalClass ℚ (n + 2)} = ⊤ := by
  rw [_root_.OAI.AlgebraicTopology.LocalHomology.Euclidean.Singular.span_standardLocalClass_succ_eq_top_iff (n + 1) (by lia)]
  exact span_standardPuncturedBoundaryClass_succ_eq_top_of_affine_isIso n

/-- 在每个至少为二的维数上，显式给出的标准相对局部类生成
有理系数局部同调群。 -/
lemma span_standardLocalClass_add_two_eq_top (n : ℕ) :
    Submodule.span ℚ {_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.standardLocalClass ℚ (n + 2)} = ⊤ :=
  span_standardLocalClass_add_two_eq_top_of_affine_isIso n

end Singular
end

end

end OAI.AlgebraicTopology.LocalHomology.PuncturedEuclidean
