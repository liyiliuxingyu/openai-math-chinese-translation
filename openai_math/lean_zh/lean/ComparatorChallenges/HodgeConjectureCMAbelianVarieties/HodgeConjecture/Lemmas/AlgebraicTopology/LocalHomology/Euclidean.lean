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
import HodgeConjecture.Mathlib.Geometry.Convex.StdSimplexMetric

import HodgeConjecture.Lemmas.AlgebraicTopology.LocalHomology.FundamentalClass
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomologyZero
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.Topology.Homotopy.Equiv

import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy

namespace OAI.AlgebraicTopology.LocalHomology.Euclidean

open scoped OAI.Geometry.Foundations.ConvexStdSimplexMetric.Convexity.StdSimplex Simplicial

open _root_.AlgebraicTopology

/-!
# 欧氏空间的局部同调

本文件建立标准去心欧氏空间对的长正合列，并计算
连接态射在显式给出的标准局部类上的取值。这些是从链的层面
证明标准类生成局部同调群所需的准备工作。
-/

noncomputable section

open _root_.CategoryTheory Limits ContinuousMap
open scoped _root_.OAI.Geometry.Foundations.ConvexStdSimplexMetric.Convexity.StdSimplex Simplicial

section
namespace Singular

/-- 从 `n + 1` 次相对同调到子空间
`n` 次同调的连接映射。 -/
def relativeSingularBoundary (X : TopPair) (n : ℕ) :
    _root_.OAI.AlgebraicTopology.Singular.Cohomology.RelativeHomology ℚ X (n + 1) ⟶ _root_.OAI.AlgebraicTopology.Singular.Cohomology.Homology ℚ X.snd n :=
  (_root_.OAI.AlgebraicTopology.Singular.CohomologyTo.relativeChainShortComplex_shortExact ℚ X).δ (n + 1) n
    (ComplexShape.down_mk (n + 1) n (by lia))

/-- 拓扑空间对的长正合列在相对同调项处的正合性。 -/
lemma relativeSingular_homology_exact_relative (X : TopPair) (n : ℕ) :
    (ShortComplex.mk
      (_root_.OAI.AlgebraicTopology.Singular.CohomologyTo.relativeHomologyProjection ℚ X (n + 1))
      (relativeSingularBoundary X n)
      (by
        exact (_root_.OAI.AlgebraicTopology.Singular.CohomologyTo.relativeChainShortComplex_shortExact ℚ X).comp_δ
          (n + 1) n (ComplexShape.down_mk (n + 1) n (by lia)))).Exact :=
  (_root_.OAI.AlgebraicTopology.Singular.CohomologyTo.relativeChainShortComplex_shortExact ℚ X).homology_exact₃
    (n + 1) n (ComplexShape.down_mk (n + 1) n (by lia))

lemma standardSubspaceBoundaryChain_inclusion (n : ℕ) :
    _root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClassBoundary.Singular.standardSubspaceBoundaryChain n ≫
      ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.chainPairFunctor ℚ).obj (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ (n + 1))).hom.f n =
    _root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.standardAmbientSimplexChain ℚ (n + 1) ≫
      ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.chainPairFunctor ℚ).obj
        (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ (n + 1))).right.d (n + 1) n := by
  rw [_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClassBoundary.Singular.standardSubspaceBoundaryChain, Preadditive.sum_comp]
  simp_rw [Preadditive.zsmul_comp, _root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.standardFaceChain_inclusion]
  exact (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.standardAmbientSimplexChain_boundary ℚ n).symm

lemma standardSubspaceBoundaryChain_boundary (n : ℕ) :
    _root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClassBoundary.Singular.standardSubspaceBoundaryChain n ≫
      ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.chainPairFunctor ℚ).obj (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ (n + 1))).left.d n
        ((ComplexShape.down ℕ).next n) = 0 := by
  let f := ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.chainPairFunctor ℚ).obj (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ (n + 1))).hom
  let : Mono f := _root_.OAI.AlgebraicTopology.Singular.CohomologyTo.relativeChainMap_mono ℚ (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ (n + 1))
  rw [← cancel_mono (f.f ((ComplexShape.down ℕ).next n)), Category.assoc, ← f.comm,
    ← Category.assoc, standardSubspaceBoundaryChain_inclusion, Category.assoc,
    HomologicalComplex.d_comp_d, comp_zero]
  simp

/-- 将标准仿射单纯形的边界视为去心欧氏空间中的循环。 -/
def standardPuncturedBoundaryCycle (n : ℕ) :
    ModuleCat.of ℚ ℚ ⟶
      ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.chainPairFunctor ℚ).obj (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ (n + 1))).left.cycles n :=
  ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.chainPairFunctor ℚ).obj (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ (n + 1))).left.liftCycles
    (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClassBoundary.Singular.standardSubspaceBoundaryChain n) ((ComplexShape.down ℕ).next n) rfl
    (standardSubspaceBoundaryChain_boundary n)

/-- 标准仿射单纯形的边界在去心欧氏空间中的
同调类。 -/
def standardPuncturedBoundaryClass (n : ℕ) :
    _root_.OAI.AlgebraicTopology.Singular.Cohomology.Homology ℚ (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ (n + 1)).snd n :=
  ((standardPuncturedBoundaryCycle n ≫
    ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.chainPairFunctor ℚ).obj
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ (n + 1))).left.homologyπ n).hom) 1

lemma standardLocalCycle_comp_relativeSingularBoundary (n : ℕ) :
    _root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.standardLocalCycle ℚ (n + 1) ≫
        (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.standardLocalRelativeChainComplex ℚ (n + 1)).homologyπ (n + 1) ≫
        relativeSingularBoundary (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ (n + 1)) n =
      standardPuncturedBoundaryCycle n ≫
        ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.chainPairFunctor ℚ).obj
          (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ (n + 1))).left.homologyπ n := by
  let hS := _root_.OAI.AlgebraicTopology.Singular.CohomologyTo.relativeChainShortComplex_shortExact ℚ
    (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ (n + 1))
  exact hS.δ_eq (n + 1) n (ComplexShape.down_mk (n + 1) n (by lia))
    (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.standardLocalChain ℚ (n + 1)) (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.standardLocalChain_boundary_succ ℚ n)
    (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.standardAmbientSimplexChain ℚ (n + 1)) rfl
    (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClassBoundary.Singular.standardSubspaceBoundaryChain n) (standardSubspaceBoundaryChain_inclusion n)
    ((ComplexShape.down ℕ).next n) rfl

/-- 连接映射将标准局部类映为标准仿射单纯形的带定向
边界的同调类。 -/
lemma relativeSingularBoundary_standardLocalClass (n : ℕ) :
    (relativeSingularBoundary (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ (n + 1)) n).hom
        (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.standardLocalClass ℚ (n + 1)) =
      standardPuncturedBoundaryClass n :=
  ConcreteCategory.congr_hom (standardLocalCycle_comp_relativeSingularBoundary n) 1

/-! ### 环境欧氏空间的可缩性 -/

/-- 给定的同伦等价在有理系数奇异同调上诱导出同构。 -/
def rationalSingularHomologyIsoOfHomotopyEquiv
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (k : ℕ) (e : X ≃ₕ Y) :
    _root_.OAI.AlgebraicTopology.Singular.Cohomology.Homology ℚ (TopCat.of X) k ≅ _root_.OAI.AlgebraicTopology.Singular.Cohomology.Homology ℚ (TopCat.of Y) k :=
  let F := (singularHomologyFunctor (ModuleCat ℚ) k).obj (ModuleCat.of ℚ ℚ)
  let f : TopCat.of X ⟶ TopCat.of Y := TopCat.ofHom e.toFun
  let g : TopCat.of Y ⟶ TopCat.of X := TopCat.ofHom e.invFun
  CategoryTheory.Iso.mk (F.map f) (F.map g) (by
    rw [← F.map_comp, ← F.map_id]
    exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
      e.left_inv.some (ModuleCat.of ℚ ℚ) k) (by
    rw [← F.map_comp, ← F.map_id]
    exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
      e.right_inv.some (ModuleCat.of ℚ ℚ) k)

/-- 实坐标空间的正次数有理系数奇异同调为零。 -/
lemma standardRealModel_homology_isZero (d k : ℕ) (hk : k ≠ 0) :
    IsZero (_root_.OAI.AlgebraicTopology.Singular.Cohomology.Homology ℚ (TopCat.of (Fin d → ℝ)) k) := by
  let e := (ContractibleSpace.hequiv_unit (Fin d → ℝ)).some
  exact (AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
    (ModuleCat (R := ℚ)) k (ModuleCat.of ℚ ℚ) (TopCat.of Unit) hk).of_iso
      (rationalSingularHomologyIsoOfHomotopyEquiv k e)

/-- 在正次数上，连接映射将欧氏空间的局部同调与
相应去心空间的低一次同调等同起来。 -/
def standardPuncturedRelativeBoundaryIso (n : ℕ) (hn : n ≠ 0) :
    _root_.OAI.AlgebraicTopology.Singular.Cohomology.RelativeHomology ℚ (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ (n + 1)) (n + 1) ≅
      _root_.OAI.AlgebraicTopology.Singular.Cohomology.Homology ℚ (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ (n + 1)).snd n :=
  (_root_.OAI.AlgebraicTopology.Singular.CohomologyTo.relativeChainShortComplex_shortExact ℚ (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ (n + 1))).δIso
    (n + 1) n (ComplexShape.down_mk (n + 1) n (by lia))
    (standardRealModel_homology_isZero (n + 1) (n + 1) (by lia))
    (standardRealModel_homology_isZero (n + 1) n hn)

lemma standardPuncturedRelativeBoundaryIso_hom (n : ℕ) (hn : n ≠ 0) :
    (standardPuncturedRelativeBoundaryIso n hn).hom =
      relativeSingularBoundary (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ (n + 1)) n := rfl

/-- 维数大于一时，标准局部类非零当且仅当它的显式带定向边界
在去心欧氏空间的同调中非零。 -/
lemma standardLocalClass_succ_ne_zero_iff (n : ℕ) (hn : n ≠ 0) :
    _root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.standardLocalClass ℚ (n + 1) ≠ 0 ↔ standardPuncturedBoundaryClass n ≠ 0 := by
  rw [← relativeSingularBoundary_standardLocalClass n,
    ← standardPuncturedRelativeBoundaryIso_hom n hn]
  exact (standardPuncturedRelativeBoundaryIso n hn).toLinearEquiv.map_ne_zero_iff.symm

/-- 维数大于一时，标准局部类生成局部同调群当且仅当其显式带定向
边界生成去心欧氏空间的低一次同调群。 -/
lemma span_standardLocalClass_succ_eq_top_iff (n : ℕ) (hn : n ≠ 0) :
    Submodule.span ℚ {_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.standardLocalClass ℚ (n + 1)} = ⊤ ↔
      Submodule.span ℚ {standardPuncturedBoundaryClass n} = ⊤ := by
  let e := (standardPuncturedRelativeBoundaryIso n hn).toLinearEquiv
  have he : e (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.standardLocalClass ℚ (n + 1)) = standardPuncturedBoundaryClass n := by
    change (standardPuncturedRelativeBoundaryIso n hn).hom.hom
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.standardLocalClass ℚ (n + 1)) = _
    rw [standardPuncturedRelativeBoundaryIso_hom,
      relativeSingularBoundary_standardLocalClass]
  have hmap :
      (Submodule.span ℚ {_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.standardLocalClass ℚ (n + 1)}).map e.toLinearMap =
        Submodule.span ℚ {standardPuncturedBoundaryClass n} := by
    rw [Submodule.map_span]
    simp [he]
  have etop : (⊤ : Submodule ℚ _).map e.toLinearMap = ⊤ := by
    rw [Submodule.map_top]
    exact LinearMap.range_eq_top.mpr e.surjective
  constructor
  · intro h
    rw [← hmap, h, etop]
  · intro h
    apply Submodule.map_injective_of_injective e.injective
    rw [hmap, h, etop]

/-! ### 一维情形的标准类 -/

/-- 标准去心实直线上的点 `-1`。 -/
def standardNegativePoint : ({0}ᶜ : Set (Fin 1 → ℝ)) := ⟨fun _ ↦ -1, by
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
  intro h
  have := congr_fun h 0
  norm_num at this⟩

/-- 标准去心实直线上的点 `1`。 -/
def standardPositivePoint : ({0}ᶜ : Set (Fin 1 → ℝ)) := ⟨fun _ ↦ 1, by
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
  intro h
  have := congr_fun h 0
  norm_num at this⟩

/-- 负点和正点属于去心直线的不同道路连通分支。 -/
lemma standardPuncturedLine_components_ne :
    ZerothHomotopy.mk standardNegativePoint ≠
      ZerothHomotopy.mk standardPositivePoint := by
  intro h
  have hj : Joined standardNegativePoint standardPositivePoint := Quotient.exact h
  obtain ⟨p⟩ := hj
  let g : unitInterval → ℝ := fun t ↦ (p t : Fin 1 → ℝ) 0
  have hg : Continuous g :=
    (((continuous_apply (0 : Fin 1)).comp continuous_subtype_val).comp p.continuous)
  have hg0 : g 0 = -1 := by
    change (p 0 : Fin 1 → ℝ) 0 = -1
    rw [show p 0 = standardNegativePoint from p.source]
    rfl
  have hg1 : g 1 = 1 := by
    change (p 1 : Fin 1 → ℝ) 0 = 1
    rw [show p 1 = standardPositivePoint from p.target]
    rfl
  have hz : (0 : ℝ) ∈ Set.range g :=
    intermediate_value_univ (0 : unitInterval) (1 : unitInterval) hg (by
      rw [hg0, hg1]
      norm_num)
  obtain ⟨t, ht⟩ := hz
  apply (p t).property
  ext j
  fin_cases j
  exact ht

lemma standardFaceSimplex_zero_point :
    TopCat.toSSetObj₀Equiv (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.standardFaceSimplex 0 (0 : Fin 2)) =
      standardNegativePoint := by
  change _root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.standardFaceMap 0 (0 : Fin 2)
    (default : Convexity.StdSimplex ℝ (Fin 1)) = standardNegativePoint
  rw [Subsingleton.elim (default : Convexity.StdSimplex ℝ (Fin 1)) (Convexity.StdSimplex.single 0)]
  ext j
  fin_cases j
  simp [_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.standardFaceMap, _root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.standardAffineSimplex, Convexity.StdSimplex.map, standardNegativePoint]

lemma standardFaceSimplex_one_point :
    TopCat.toSSetObj₀Equiv (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.standardFaceSimplex 0 (1 : Fin 2)) =
      standardPositivePoint := by
  change _root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.standardFaceMap 0 (1 : Fin 2)
    (default : Convexity.StdSimplex ℝ (Fin 1)) = standardPositivePoint
  rw [Subsingleton.elim (default : Convexity.StdSimplex ℝ (Fin 1)) (Convexity.StdSimplex.single 0)]
  ext j
  fin_cases j
  simp [_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.standardFaceMap, _root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.standardAffineSimplex, Convexity.StdSimplex.map, standardPositivePoint]

/-- 标准一维单纯形的两个顶点代表去心直线的
不同连通分支。 -/
lemma standardFaceSimplex_components_ne :
    SSet.π₀.mk (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.standardFaceSimplex 0 (0 : Fin 2)) ≠
      SSet.π₀.mk (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.standardFaceSimplex 0 (1 : Fin 2)) := by
  intro h
  have hz := congrArg
    (TopCat.zerothHomotopyEquiv (X := (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ 1).snd)).symm h
  simp only [TopCat.zerothHomotopyEquiv_symm_mk] at hz
  rw [standardFaceSimplex_zero_point, standardFaceSimplex_one_point] at hz
  exact standardPuncturedLine_components_ne hz

/-- 将标准一维单纯形的一个顶点视作去心直线中的零维循环。 -/
def standardPuncturedFaceCycle (i : Fin 2) :
    ModuleCat.of ℚ ℚ ⟶
      ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.chainPairFunctor ℚ).obj (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ 1)).left.cycles 0 :=
  ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.chainPairFunctor ℚ).obj (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ 1)).left.liftCycles
    (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.standardSubspaceFaceChain ℚ 0 i) 0 (by simp) (by simp)

lemma standardPuncturedBoundaryCycle_zero_eq :
    standardPuncturedBoundaryCycle 0 =
      standardPuncturedFaceCycle 0 - standardPuncturedFaceCycle 1 := by
  rw [← cancel_mono
    (((_root_.OAI.AlgebraicTopology.Singular.Cohomology.chainPairFunctor ℚ).obj (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ 1)).left.iCycles 0)]
  rw [Preadditive.sub_comp]
  simp only [standardPuncturedBoundaryCycle, standardPuncturedFaceCycle,
    HomologicalComplex.liftCycles_i]
  change (∑ i : Fin 2, (-1 : ℤ) ^ i.val • _root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.standardSubspaceFaceChain ℚ 0 i) =
    _root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.standardSubspaceFaceChain ℚ 0 0 - _root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.standardSubspaceFaceChain ℚ 0 1
  norm_num
  rw [sub_eq_add_neg]

set_option backward.isDefEq.respectTransparency false in
lemma standardPuncturedFaceCycle_homology₀Iso (i : Fin 2) :
    standardPuncturedFaceCycle i ≫
        ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.chainPairFunctor ℚ).obj (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ 1)).left.homologyπ 0 ≫
        ((TopCat.toSSet.obj (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ 1).snd).homology₀Iso
          (ModuleCat.of ℚ ℚ)).hom =
      Sigma.ι (fun (_ : (TopCat.toSSet.obj (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ 1).snd).π₀) ↦
        ModuleCat.of ℚ ℚ) (SSet.π₀.mk (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.standardFaceSimplex 0 i)) :=
  SSet.liftCycles_ιChainComplex_homologyπ_homology₀Iso_hom
    (TopCat.toSSet.obj (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ 1).snd) (ModuleCat.of ℚ ℚ)
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.standardFaceSimplex 0 i)

set_option backward.isDefEq.respectTransparency false in
lemma standardPuncturedBoundaryCycle_homology₀Iso :
    standardPuncturedBoundaryCycle 0 ≫
        ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.chainPairFunctor ℚ).obj (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ 1)).left.homologyπ 0 ≫
        ((TopCat.toSSet.obj (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ 1).snd).homology₀Iso
          (ModuleCat.of ℚ ℚ)).hom =
      Sigma.ι (fun (_ : (TopCat.toSSet.obj (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ 1).snd).π₀) ↦
          ModuleCat.of ℚ ℚ) (SSet.π₀.mk (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.standardFaceSimplex 0 0)) -
        Sigma.ι (fun (_ : (TopCat.toSSet.obj (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ 1).snd).π₀) ↦
          ModuleCat.of ℚ ℚ) (SSet.π₀.mk (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.standardFaceSimplex 0 1)) := by
  rw [standardPuncturedBoundaryCycle_zero_eq, Preadditive.sub_comp,
    standardPuncturedFaceCycle_homology₀Iso, standardPuncturedFaceCycle_homology₀Iso]

open scoped Classical in
/-- 检测去心直线负半轴分支的线性泛函。 -/
def standardPuncturedBoundaryDetector :
    (∐ (fun (_ : (TopCat.toSSet.obj (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ 1).snd).π₀) ↦
      ModuleCat.of ℚ ℚ)) ⟶ ModuleCat.of ℚ ℚ :=
  Sigma.desc fun j ↦
    if j = SSet.π₀.mk (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.standardFaceSimplex 0 0) then 𝟙 _ else 0

set_option backward.isDefEq.respectTransparency false in
lemma standardPuncturedBoundaryCycle_detect :
    standardPuncturedBoundaryCycle 0 ≫
        ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.chainPairFunctor ℚ).obj (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ 1)).left.homologyπ 0 ≫
        ((TopCat.toSSet.obj (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ 1).snd).homology₀Iso
          (ModuleCat.of ℚ ℚ)).hom ≫ standardPuncturedBoundaryDetector = 𝟙 _ := by
  calc
    _ = (standardPuncturedBoundaryCycle 0 ≫
          ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.chainPairFunctor ℚ).obj (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ 1)).left.homologyπ 0 ≫
          ((TopCat.toSSet.obj (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ 1).snd).homology₀Iso
            (ModuleCat.of ℚ ℚ)).hom) ≫ standardPuncturedBoundaryDetector := by
            simp only [Category.assoc]
    _ = _ := by
      rw [standardPuncturedBoundaryCycle_homology₀Iso, Preadditive.sub_comp]
      simp [standardPuncturedBoundaryDetector, Ne.symm standardFaceSimplex_components_ne]

set_option backward.isDefEq.respectTransparency false in
/-- 标准一维单纯形的带定向边界在去心直线的零维
同调中非零。 -/
lemma standardPuncturedBoundaryClass_zero_ne_zero :
    standardPuncturedBoundaryClass 0 ≠ 0 := by
  intro h
  have hdet := ConcreteCategory.congr_hom standardPuncturedBoundaryCycle_detect 1
  change (standardPuncturedBoundaryDetector.hom
      (((TopCat.toSSet.obj (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ 1).snd).homology₀Iso
        (ModuleCat.of ℚ ℚ)).hom.hom (standardPuncturedBoundaryClass 0))) = 1 at hdet
  rw [h] at hdet
  norm_num at hdet

/-- 显式给出的标准局部类在
`H₁(ℝ, ℝ ∖ {0}; ℚ)` 中非零。 -/
lemma standardLocalClass_one_ne_zero : _root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.standardLocalClass ℚ 1 ≠ 0 := by
  intro h
  apply standardPuncturedBoundaryClass_zero_ne_zero
  rw [← relativeSingularBoundary_standardLocalClass 0, h, map_zero]

end Singular
end

end

end OAI.AlgebraicTopology.LocalHomology.Euclidean
