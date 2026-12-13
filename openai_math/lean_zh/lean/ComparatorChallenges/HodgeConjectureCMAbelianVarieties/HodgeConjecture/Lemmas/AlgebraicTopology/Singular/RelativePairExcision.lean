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
import HodgeConjecture.Lemmas.AlgebraicTopology.LocalHomology.ChartFundamentalClass
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Excision.Field
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.QuasiIso

import Mathlib.Algebra.Homology.HomologySequenceLemmas

namespace OAI.AlgebraicTopology.Singular.RelativePairExcision

/-!
# 点的开邻域的相对切除定理

本文件证明局部基本类所需的奇异同调切除定理的单点补集
形式。若 `U` 是点 `x` 在 `T₁` 空间 `X` 中的开邻域，则包含映射诱导
如下同构

`Hₙ(U, U ∖ {x}; ℚ) ≅ Hₙ(X, X ∖ {x}; ℚ)`。

证明将已经建立的仿射细分小链定理应用于由两个集合组成的
覆盖 `U, X ∖ {x}`。
-/

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits Simplicial Set
open scoped Simplicial

section
section

variable {X : Type} [TopologicalSpace X] [T1Space X]

/-- 给定包含点的子集，对应的空间对为 `(U, U ∖ {x})`，其中 `U` 包含 `x`。 -/
abbrev neighborhoodPointComplementPair (U : Set X) (x : X) : TopPair :=
  TopPair.ofSubset (X := TopCat.of U) {u | u.1 ≠ x}

/-- 从邻域及其单点补集构成的空间对到环境空间及其单点补集构成的
空间对的包含映射。 -/
def neighborhoodPointComplementPairMap (U : Set X) (x : X) :
    neighborhoodPointComplementPair U x ⟶ _root_.OAI.AlgebraicTopology.LocalHomology.ChartFundamentalClass.Singular.pointComplementPair x :=
  TopPair.ofHom
    (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)
    (TopCat.ofHom ⟨fun u ↦ ⟨u.1.1, u.2⟩,
      continuous_subtype_val.comp continuous_subtype_val |>.subtype_mk _⟩)
    (by ext u; rfl)

/-- 单点切除所用的二元覆盖，由该点的邻域和该点的
补集组成。 -/
def pointExcisionCover (U : Set X) (x : X) : Bool → Set (TopCat.of X) :=
  fun b ↦ if b then U else {x}ᶜ

lemma pointExcisionCover_isOpen (U : Set X) (x : X) (hU : IsOpen U) :
    ∀ b, IsOpen (pointExcisionCover U x b) := by
  intro b
  cases b with
  | false => exact isClosed_singleton.isOpen_compl
  | true => exact hU

omit [T1Space X] in
lemma pointExcisionCover_iUnion (U : Set X) (x : X) (hx : x ∈ U) :
    ⋃ b, pointExcisionCover U x b = Set.univ := by
  apply Set.eq_univ_of_forall
  intro y
  by_cases hy : y = x
  · exact Set.mem_iUnion.2 ⟨true, by simpa [pointExcisionCover, hy] using hx⟩
  · exact Set.mem_iUnion.2 ⟨false, by simpa [pointExcisionCover]⟩

/-- 单点切除覆盖所对应的小奇异子复形上的有理系数链。 -/
abbrev PointExcisionSmallChainComplex (U : Set X) (x : X) :
    ChainComplex (ModuleCat ℚ) ℕ :=
  _root_.OAI.AlgebraicTopology.Singular.ExcisionField.CoverSmallRationalSingularChainComplex (TopCat.of X) (pointExcisionCover U x)

/-- 将单点补集嵌入环境空间的包含映射，其陪域已显式固定，
以免在子空间的定义相等的不同表示之间进行转移。 -/
def pointComplementAmbientInclusion (x : X) :
    (_root_.OAI.AlgebraicTopology.LocalHomology.ChartFundamentalClass.Singular.pointComplementPair x).snd ⟶ TopCat.of X :=
  TopCat.ofHom ⟨fun y ↦ y.1, continuous_subtype_val⟩

/-- 从单点补集到单点切除覆盖中由 `false` 标记的成员的映射，
它在点上是恒等映射。 -/
def pointComplementToFalseCoverMember (U : Set X) (x : X) :
    (_root_.OAI.AlgebraicTopology.LocalHomology.ChartFundamentalClass.Singular.pointComplementPair x).snd ⟶ TopCat.of (pointExcisionCover U x false) :=
  TopCat.ofHom ⟨Set.codRestrict (pointComplementAmbientInclusion x)
      (pointExcisionCover U x false) (fun y ↦ by change y.1 ≠ x; exact y.2),
    (pointComplementAmbientInclusion x).hom.continuous.codRestrict _⟩

/-- 从单点补集的链到小链的链映射。 -/
def pointComplementToExcisionSmallSingularSet (U : Set X) (x : X) :
    TopCat.toSSet.obj (_root_.OAI.AlgebraicTopology.LocalHomology.ChartFundamentalClass.Singular.pointComplementPair x).snd ⟶
      _root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex (TopCat.of X) (pointExcisionCover U x) :=
  SSet.Subcomplex.lift
    (TopCat.toSSet.map (pointComplementAmbientInclusion x)) (by
      intro n z hz
      rw [_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.mem_coverSmallSingularSubcomplex_iff]
      refine ⟨false, ?_⟩
      change z ∈ Set.range ((TopCat.toSSet.map
        (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.topologicalSubsetInclusion (TopCat.of X) (pointExcisionCover U x false))).app n)
      obtain ⟨a, rfl⟩ := hz
      refine ⟨(TopCat.toSSet.map (pointComplementToFalseCoverMember U x)).app n a, ?_⟩
      apply ((TopCat.of X).toSSetObjEquiv n).injective
      ext t
      rfl)

omit [T1Space X] in
@[reassoc (attr := simp)]
lemma pointComplementToExcisionSmallSingularSet_comp_inclusion
    (U : Set X) (x : X) :
    pointComplementToExcisionSmallSingularSet U x ≫
        (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex (TopCat.of X) (pointExcisionCover U x)).ι =
      TopCat.toSSet.map (pointComplementAmbientInclusion x) := rfl

def pointComplementToExcisionSmallChains (U : Set X) (x : X) :
    (TopCat.toSSet.obj (_root_.OAI.AlgebraicTopology.LocalHomology.ChartFundamentalClass.Singular.pointComplementPair x).snd).chainComplex
        (ModuleCat.of ℚ ℚ) ⟶
      PointExcisionSmallChainComplex U x :=
  SSet.chainComplexMap
    (pointComplementToExcisionSmallSingularSet U x)
    (ModuleCat.of ℚ ℚ)

/-- 以单点切除的小相对链复形为余核的箭头。 -/
def pointExcisionSmallChainArrow (U : Set X) (x : X) :
    Arrow (_root_.OAI.AlgebraicTopology.Singular.Cohomology.ChainCategory ℚ) :=
  Arrow.mk (pointComplementToExcisionSmallChains U x)

/-- 将从属于单点切除覆盖的小链模去避开该点的链，所得的相对商复形。 -/
abbrev PointExcisionSmallRelativeChainComplex (U : Set X) (x : X) :
    _root_.OAI.AlgebraicTopology.Singular.Cohomology.ChainCategory ℚ :=
  (Limits.coker (C := _root_.OAI.AlgebraicTopology.Singular.Cohomology.ChainCategory ℚ)).obj (pointExcisionSmallChainArrow U x)

/-- 若小单纯形来自覆盖中单点补集这一成员，
则它避开 `x`。 -/
def PointExcisionSmallSimplex.AvoidsPoint (U : Set X) (x : X) {n : ℕ}
    (σ : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex (TopCat.of X) (pointExcisionCover U x) : SSet)
      _⦋n⦌) : Prop :=
  ∃ a : (TopCat.toSSet.obj (_root_.OAI.AlgebraicTopology.LocalHomology.ChartFundamentalClass.Singular.pointComplementPair x).snd) _⦋n⦌,
    (TopCat.toSSet.map (pointComplementAmbientInclusion x)).app _ a =
      σ.1

instance (U : Set X) (x : X) {n : ℕ}
    (σ : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex (TopCat.of X) (pointExcisionCover U x) : SSet)
      _⦋n⦌) : Decidable (PointExcisionSmallSimplex.AvoidsPoint U x σ) :=
  Classical.propDecidable _

omit [T1Space X] in
lemma PointExcisionSmallSimplex.avoidsPoint_face (U : Set X) (x : X) {n : ℕ}
    (σ : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex (TopCat.of X) (pointExcisionCover U x) : SSet)
      _⦋n + 1⦌)
    (hσ : PointExcisionSmallSimplex.AvoidsPoint U x σ) (i : Fin (n + 2)) :
    PointExcisionSmallSimplex.AvoidsPoint U x
      ((_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex (TopCat.of X) (pointExcisionCover U x) : SSet).δ i σ) := by
  obtain ⟨a, ha⟩ := hσ
  exact ⟨(TopCat.toSSet.obj (_root_.OAI.AlgebraicTopology.LocalHomology.ChartFundamentalClass.Singular.pointComplementPair x).snd).δ i a,
    congrArg (fun z ↦ (TopCat.toSSet.obj (TopCat.of X)).δ i z) ha⟩

omit [T1Space X] in
/-- 没有避开 `x` 的小单纯形来自覆盖中邻域这一成员。 -/
lemma PointExcisionSmallSimplex.exists_neighborhoodPreimage (U : Set X) (x : X) {n : ℕ}
    (σ : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex (TopCat.of X) (pointExcisionCover U x) : SSet)
      _⦋n⦌)
    (hσ : ¬ PointExcisionSmallSimplex.AvoidsPoint U x σ) :
    ∃ y : (TopCat.toSSet.obj (TopCat.of U)) _⦋n⦌,
      (TopCat.toSSet.map (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.topologicalSubsetInclusion (TopCat.of X) U)).app _ y = σ.1 := by
  obtain ⟨b, y, hy⟩ :=
    (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.mem_coverSmallSingularSubcomplex_iff_exists_preimage
      (TopCat.of X) (pointExcisionCover U x) σ.1).mp σ.2
  cases b with
  | false =>
      dsimp [pointExcisionCover] at y hy
      exact False.elim (hσ ⟨y, hy⟩)
  | true =>
      dsimp [pointExcisionCover] at y hy
      exact ⟨y, hy⟩

/-- 为没有避开 `x` 的小单纯形选定的到邻域中的提升。 -/
def PointExcisionSmallSimplex.neighborhoodPreimage (U : Set X) (x : X) {n : ℕ}
    (σ : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex (TopCat.of X) (pointExcisionCover U x) : SSet)
      _⦋n⦌)
    (hσ : ¬ PointExcisionSmallSimplex.AvoidsPoint U x σ) :
    (TopCat.toSSet.obj (TopCat.of U)) _⦋n⦌ :=
  Classical.choose (PointExcisionSmallSimplex.exists_neighborhoodPreimage U x σ hσ)

omit [T1Space X] in
lemma PointExcisionSmallSimplex.neighborhoodPreimage_map (U : Set X) (x : X) {n : ℕ}
    (σ : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex (TopCat.of X) (pointExcisionCover U x) : SSet)
      _⦋n⦌)
    (hσ : ¬ PointExcisionSmallSimplex.AvoidsPoint U x σ) :
    (TopCat.toSSet.map (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.topologicalSubsetInclusion (TopCat.of X) U)).app _
        (PointExcisionSmallSimplex.neighborhoodPreimage U x σ hσ) = σ.1 :=
  Classical.choose_spec (PointExcisionSmallSimplex.exists_neighborhoodPreimage U x σ hσ)

/-- `U` 中避开 `x` 的奇异单纯形可提升到子空间 `U ∖ {x}`。 -/
def neighborhoodPointComplementSimplexOfAvoids (U : Set X) (x : X) {n : ℕ}
    (u : (TopCat.toSSet.obj (TopCat.of U)) _⦋n⦌)
    (hu : ∀ t, (((TopCat.of U).toSSetObjEquiv _ u) t).1 ≠ x) :
    (TopCat.toSSet.obj (neighborhoodPointComplementPair U x).snd) _⦋n⦌ :=
  ((neighborhoodPointComplementPair U x).snd.toSSetObjEquiv _).symm
    ⟨fun t ↦ ⟨((TopCat.of U).toSSetObjEquiv _ u) t, hu t⟩,
      ((TopCat.of U).toSSetObjEquiv _ u).continuous.subtype_mk _⟩

omit [T1Space X] in
lemma neighborhoodPointComplementSimplexOfAvoids_map (U : Set X) (x : X) {n : ℕ}
    (u : (TopCat.toSSet.obj (TopCat.of U)) _⦋n⦌)
    (hu : ∀ t, (((TopCat.of U).toSSetObjEquiv _ u) t).1 ≠ x) :
    (TopCat.toSSet.map (neighborhoodPointComplementPair U x).map).app _
        (neighborhoodPointComplementSimplexOfAvoids U x u hu) = u := rfl

omit [T1Space X] in
/-- 与 `X ∖ {x}` 中的某个单纯形相等，表明 `U` 的该单纯形避开 `x`。 -/
lemma neighborhoodSimplex_avoids_of_ambient_eq (U : Set X) (x : X) {n : ℕ}
    (u : (TopCat.toSSet.obj (TopCat.of U)) _⦋n⦌)
    (a : (TopCat.toSSet.obj (_root_.OAI.AlgebraicTopology.LocalHomology.ChartFundamentalClass.Singular.pointComplementPair x).snd) _⦋n⦌)
    (h : (TopCat.toSSet.map (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.topologicalSubsetInclusion (TopCat.of X) U)).app _ u =
      (TopCat.toSSet.map (pointComplementAmbientInclusion x)).app _ a) :
    ∀ t, (((TopCat.of U).toSSetObjEquiv _ u) t).1 ≠ x := by
  intro t hut
  have ht := congrArg (fun z ↦ ((TopCat.of X).toSSetObjEquiv _ z) t) h
  change (((TopCat.of U).toSSetObjEquiv _ u) t).1 =
    (((_root_.OAI.AlgebraicTopology.LocalHomology.ChartFundamentalClass.Singular.pointComplementPair x).snd.toSSetObjEquiv _ a) t).1 at ht
  exact (((_root_.OAI.AlgebraicTopology.LocalHomology.ChartFundamentalClass.Singular.pointComplementPair x).snd.toSSetObjEquiv _ a) t).2
    (by simpa using ht.symm.trans hut)

omit [T1Space X] in
lemma neighborhoodInclusion_singular_injective (U : Set X) {n : ℕ} :
    Function.Injective
      ((TopCat.toSSet.map (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.topologicalSubsetInclusion (TopCat.of X) U)).app
        (Opposite.op (SimplexCategory.mk n))) := by
  intro a b h
  apply ((TopCat.of U).toSSetObjEquiv _).injective
  ext t
  exact congrArg (fun z ↦ ((TopCat.of X).toSSetObjEquiv _ z) t) h

/-- 邻域中也可由单点补集中的单纯形表示的单纯形，在投影到
邻域的相对链复形后为零。 -/
abbrev neighborhoodSubspaceChainMap (U : Set X) (x : X) :
    (TopCat.toSSet.obj (neighborhoodPointComplementPair U x).snd).chainComplex
        (ModuleCat.of ℚ ℚ) ⟶
      (TopCat.toSSet.obj (TopCat.of U)).chainComplex (ModuleCat.of ℚ ℚ) :=
  SSet.chainComplexMap (TopCat.toSSet.map (neighborhoodPointComplementPair U x).map)
    (ModuleCat.of ℚ ℚ)

/-- 邻域所对应空间对的相对链投影，显式写出其源为邻域的
绝对链复形。 -/
abbrev neighborhoodRelativeProjection (U : Set X) (x : X) :
    (TopCat.toSSet.obj (TopCat.of U)).chainComplex (ModuleCat.of ℚ ℚ) ⟶
      (_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainFunctor ℚ).obj (neighborhoodPointComplementPair U x) :=
  _root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainProjection ℚ (neighborhoodPointComplementPair U x)

def neighborhoodRelativeProjectionComponent (U : Set X) (x : X) (n : ℕ) :
    ((TopCat.toSSet.obj (TopCat.of U)).chainComplex (ModuleCat.of ℚ ℚ)).X n ⟶
      (_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainFunctor ℚ).obj (neighborhoodPointComplementPair U x) |>.X n :=
  (neighborhoodRelativeProjection U x).f n

omit [T1Space X] in
lemma neighborhoodRelativeProjectionComponent_comm (U : Set X) (x : X) (n : ℕ) :
    neighborhoodRelativeProjectionComponent U x (n + 1) ≫
        ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainFunctor ℚ).obj
          (neighborhoodPointComplementPair U x)).d (n + 1) n =
      ((TopCat.toSSet.obj (TopCat.of U)).chainComplex
        (ModuleCat.of ℚ ℚ)).d (n + 1) n ≫
        neighborhoodRelativeProjectionComponent U x n :=
  (_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainProjection ℚ (neighborhoodPointComplementPair U x)).comm (n + 1) n

omit [T1Space X] in
lemma neighborhoodSubspaceChainMap_comp_relativeProjection (U : Set X) (x : X) :
    neighborhoodSubspaceChainMap U x ≫
      neighborhoodRelativeProjection U x = 0 :=
  _root_.OAI.AlgebraicTopology.Singular.CohomologyTo.subspaceChainMap_relativeChainProjection ℚ (neighborhoodPointComplementPair U x)

omit [T1Space X] in
lemma neighborhoodSimplex_projection_zero_of_ambient_eq
    (U : Set X) (x : X) {n : ℕ}
    (u : (TopCat.toSSet.obj (TopCat.of U)) _⦋n⦌)
    (a : (TopCat.toSSet.obj (_root_.OAI.AlgebraicTopology.LocalHomology.ChartFundamentalClass.Singular.pointComplementPair x).snd) _⦋n⦌)
    (h : (TopCat.toSSet.map (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.topologicalSubsetInclusion (TopCat.of X) U)).app _ u =
      (TopCat.toSSet.map (pointComplementAmbientInclusion x)).app _ a) :
    (TopCat.toSSet.obj (TopCat.of U)).ιChainComplex u ≫
        neighborhoodRelativeProjectionComponent U x n = 0 := by
  let hu := neighborhoodSimplex_avoids_of_ambient_eq U x u a h
  let v := neighborhoodPointComplementSimplexOfAvoids U x u hu
  have hv := neighborhoodPointComplementSimplexOfAvoids_map U x u hu
  have hvchain :
      (TopCat.toSSet.obj (neighborhoodPointComplementPair U x).snd).ιChainComplex v ≫
          (neighborhoodSubspaceChainMap U x).f n =
        (TopCat.toSSet.obj (TopCat.of U)).ιChainComplex u := by
    change (TopCat.toSSet.obj (neighborhoodPointComplementPair U x).snd).ιChainComplex v ≫
      (SSet.chainComplexMap
        (TopCat.toSSet.map (neighborhoodPointComplementPair U x).map)
        (ModuleCat.of ℚ ℚ)).f n = _
    rw [SSet.ι_chainComplexMap_f, hv]
    rfl
  have hc := congrArg (fun f ↦ f.f n)
    (neighborhoodSubspaceChainMap_comp_relativeProjection U x)
  change (neighborhoodSubspaceChainMap U x).f n ≫
    neighborhoodRelativeProjectionComponent U x n = 0 at hc
  calc
    (TopCat.toSSet.obj (TopCat.of U)).ιChainComplex u ≫
        neighborhoodRelativeProjectionComponent U x n =
      ((TopCat.toSSet.obj (neighborhoodPointComplementPair U x).snd).ιChainComplex v ≫
        (neighborhoodSubspaceChainMap U x).f n) ≫
          neighborhoodRelativeProjectionComponent U x n := by
            rw [hvchain]
    _ = (TopCat.toSSet.obj (neighborhoodPointComplementPair U x).snd).ιChainComplex v ≫
        ((neighborhoodSubspaceChainMap U x).f n ≫
          neighborhoodRelativeProjectionComponent U x n) := Category.assoc _ _ _
    _ = 0 := by rw [hc, comp_zero]

/-- 对作为基向量的单纯形，若它避开指定点则将其映为零，否则将它提升到
邻域中，再投影到相对链。 -/
def pointExcisionSmallToNeighborhoodRelativeComponent (U : Set X) (x : X) (n : ℕ) :
    (PointExcisionSmallChainComplex U x).X n ⟶
      ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainFunctor ℚ).obj (neighborhoodPointComplementPair U x)).X n :=
  ((_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex (TopCat.of X)
    (pointExcisionCover U x) : SSet).isColimitChainComplexXCofan
      (ModuleCat.of ℚ ℚ) n).desc
      (Cofan.mk _ fun σ ↦
        if hσ : PointExcisionSmallSimplex.AvoidsPoint U x σ then 0 else
          (TopCat.toSSet.obj (TopCat.of U)).ιChainComplex
              (PointExcisionSmallSimplex.neighborhoodPreimage U x σ hσ) ≫
            neighborhoodRelativeProjectionComponent U x n)

omit [T1Space X] in
@[reassoc]
lemma iota_pointExcisionSmallToNeighborhoodRelativeComponent
    (U : Set X) (x : X) (n : ℕ)
    (σ : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex (TopCat.of X) (pointExcisionCover U x) : SSet)
      _⦋n⦌) :
    (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex (TopCat.of X)
      (pointExcisionCover U x) : SSet).ιChainComplex σ ≫
        pointExcisionSmallToNeighborhoodRelativeComponent U x n =
      if hσ : PointExcisionSmallSimplex.AvoidsPoint U x σ then 0 else
        (TopCat.toSSet.obj (TopCat.of U)).ιChainComplex
            (PointExcisionSmallSimplex.neighborhoodPreimage U x σ hσ) ≫
          neighborhoodRelativeProjectionComponent U x n :=
  ((_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex (TopCat.of X)
    (pointExcisionCover U x) : SSet).isColimitChainComplexXCofan
      (ModuleCat.of ℚ ℚ) n).fac _ (Discrete.mk σ)

omit [T1Space X] in
lemma pointExcisionSmallToNeighborhoodRelativeComponent_comm
    (U : Set X) (x : X) (n : ℕ) :
    pointExcisionSmallToNeighborhoodRelativeComponent U x (n + 1) ≫
        ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainFunctor ℚ).obj
          (neighborhoodPointComplementPair U x)).d (n + 1) n =
      (PointExcisionSmallChainComplex U x).d (n + 1) n ≫
        pointExcisionSmallToNeighborhoodRelativeComponent U x n := by
  apply SSet.chainComplex_hom_ext
  intro σ
  by_cases hσ : PointExcisionSmallSimplex.AvoidsPoint U x σ
  · rw [← Category.assoc,
      iota_pointExcisionSmallToNeighborhoodRelativeComponent U x (n + 1) σ,
      dite_eq_left hσ, zero_comp, ← Category.assoc, SSet.ιChainComplex_d, Preadditive.sum_comp]
    symm
    apply Finset.sum_eq_zero
    intro i _
    rw [Preadditive.zsmul_comp,
      iota_pointExcisionSmallToNeighborhoodRelativeComponent U x n,
      dite_eq_left (PointExcisionSmallSimplex.avoidsPoint_face U x σ hσ i)]
    simp
  · rw [← Category.assoc,
      iota_pointExcisionSmallToNeighborhoodRelativeComponent U x (n + 1) σ,
      dite_eq_right hσ, Category.assoc, neighborhoodRelativeProjectionComponent_comm U x n,
      ← Category.assoc, SSet.ιChainComplex_d, Preadditive.sum_comp,
      ← Category.assoc, SSet.ιChainComplex_d, Preadditive.sum_comp]
    apply Finset.sum_congr rfl
    intro i _
    rw [Preadditive.zsmul_comp, Preadditive.zsmul_comp]
    congr 1
    by_cases hi : PointExcisionSmallSimplex.AvoidsPoint U x
        ((_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex (TopCat.of X)
          (pointExcisionCover U x) : SSet).δ i σ)
    · rw [iota_pointExcisionSmallToNeighborhoodRelativeComponent U x n, dite_eq_left hi]
      obtain ⟨a, ha⟩ := hi
      apply neighborhoodSimplex_projection_zero_of_ambient_eq U x _ a
      have hp := PointExcisionSmallSimplex.neighborhoodPreimage_map U x σ hσ
      exact (congrArg (fun z ↦ (TopCat.toSSet.obj (TopCat.of X)).δ i z) hp).trans ha.symm
    · rw [iota_pointExcisionSmallToNeighborhoodRelativeComponent U x n, dite_eq_right hi]
      congr 1
      apply congrArg (fun z ↦ (TopCat.toSSet.obj (TopCat.of U)).ιChainComplex z)
      apply neighborhoodInclusion_singular_injective U
      have hp := PointExcisionSmallSimplex.neighborhoodPreimage_map U x σ hσ
      exact (congrArg (fun z ↦ (TopCat.toSSet.obj (TopCat.of X)).δ i z) hp).trans
        (PointExcisionSmallSimplex.neighborhoodPreimage_map U x _ hi).symm

/-- 从小相对链到邻域相对链的链映射，由
丢弃避开指定点的单纯形得到。 -/
def pointExcisionSmallToNeighborhoodRelativeChainMap (U : Set X) (x : X) :
    PointExcisionSmallChainComplex U x ⟶
      (_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainFunctor ℚ).obj (neighborhoodPointComplementPair U x) where
  f n := pointExcisionSmallToNeighborhoodRelativeComponent U x n
  comm' i j hij := by
    simp only [ComplexShape.down_Rel] at hij
    subst i
    exact pointExcisionSmallToNeighborhoodRelativeComponent_comm U x j

omit [T1Space X] in
/-- 经覆盖中单点补集这一成员进入小链复形的单纯形会被判定为
避开指定点的单纯形。 -/
lemma pointComplementCoverMember_avoidsPoint (U : Set X) (x : X) {n : ℕ}
    (a : (TopCat.toSSet.obj (_root_.OAI.AlgebraicTopology.LocalHomology.ChartFundamentalClass.Singular.pointComplementPair x).snd) _⦋n⦌) :
    PointExcisionSmallSimplex.AvoidsPoint U x
      ((pointComplementToExcisionSmallSingularSet U x).app _ a) := by
  refine ⟨a, ?_⟩
  have h := congr_app
    (pointComplementToExcisionSmallSingularSet_comp_inclusion U x)
    (Opposite.op (SimplexCategory.mk n))
  exact (ConcreteCategory.congr_hom h a).symm

omit [T1Space X] in
/-- 从小链到邻域链的链映射将所有来自单点补集的链映为零。 -/
lemma pointComplementToExcisionSmallChains_comp_smallToNeighborhood
    (U : Set X) (x : X) :
    pointComplementToExcisionSmallChains U x ≫
      pointExcisionSmallToNeighborhoodRelativeChainMap U x = 0 := by
  apply HomologicalComplex.hom_ext
  intro n
  change (SSet.chainComplexMap (pointComplementToExcisionSmallSingularSet U x)
      (ModuleCat.of ℚ ℚ)).f n ≫
        pointExcisionSmallToNeighborhoodRelativeComponent U x n = 0
  apply SSet.chainComplex_hom_ext
  intro a
  rw [← Category.assoc, SSet.ι_chainComplexMap_f,
    iota_pointExcisionSmallToNeighborhoodRelativeComponent,
    dite_eq_left (pointComplementCoverMember_avoidsPoint U x a)]
  rfl

/-- 从小链到小链的相对商复形的投影。 -/
abbrev pointExcisionSmallRelativeProjection (U : Set X) (x : X) :
    PointExcisionSmallChainComplex U x ⟶
      PointExcisionSmallRelativeChainComplex U x :=
  cokernel.π (pointComplementToExcisionSmallChains U x)

/-- 从小链的相对商复形映回邻域相对链的链映射。 -/
def pointExcisionSmallRelativeToNeighborhoodRelativeChainMap (U : Set X) (x : X) :
    PointExcisionSmallRelativeChainComplex U x ⟶
      (_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainFunctor ℚ).obj (neighborhoodPointComplementPair U x) :=
  cokernel.desc (pointComplementToExcisionSmallChains U x)
    (pointExcisionSmallToNeighborhoodRelativeChainMap U x)
    (pointComplementToExcisionSmallChains_comp_smallToNeighborhood U x)

omit [T1Space X] in
@[reassoc (attr := simp)]
lemma pointExcisionSmallRelativeProjection_comp_toNeighborhood
    (U : Set X) (x : X) :
    pointExcisionSmallRelativeProjection U x ≫
        pointExcisionSmallRelativeToNeighborhoodRelativeChainMap U x =
      pointExcisionSmallToNeighborhoodRelativeChainMap U x :=
  cokernel.π_desc _ _ _

/-- 从 `U ∖ {x}` 到 `X ∖ {x}` 的包含映射。 -/
def neighborhoodPointComplementToPointComplement (U : Set X) (x : X) :
    (neighborhoodPointComplementPair U x).snd ⟶ (_root_.OAI.AlgebraicTopology.LocalHomology.ChartFundamentalClass.Singular.pointComplementPair x).snd :=
  TopCat.ofHom ⟨fun u ↦ ⟨u.1.1, u.2⟩,
    continuous_subtype_val.comp continuous_subtype_val |>.subtype_mk _⟩

/-- 从邻域到单点切除覆盖中由 `true` 标记的成员的映射，
它在点上是恒等映射。 -/
def neighborhoodToTrueCoverMember (U : Set X) (x : X) :
    TopCat.of U ⟶ TopCat.of (pointExcisionCover U x true) :=
  TopCat.ofHom ⟨Set.codRestrict (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.topologicalSubsetInclusion (TopCat.of X) U)
      (pointExcisionCover U x true) (fun y ↦ by change y.1 ∈ U; exact y.2),
    (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.topologicalSubsetInclusion (TopCat.of X) U).hom.continuous.codRestrict _⟩

/-- 从邻域的链到从属于单点切除覆盖的小链的链映射。 -/
def neighborhoodToPointExcisionSmallSingularSet (U : Set X) (x : X) :
    TopCat.toSSet.obj (TopCat.of U) ⟶
      _root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex (TopCat.of X) (pointExcisionCover U x) :=
  SSet.Subcomplex.lift
    (TopCat.toSSet.map (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.topologicalSubsetInclusion (TopCat.of X) U)) (by
      intro n z hz
      rw [_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.mem_coverSmallSingularSubcomplex_iff]
      refine ⟨true, ?_⟩
      change z ∈ Set.range ((TopCat.toSSet.map
        (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.topologicalSubsetInclusion (TopCat.of X) (pointExcisionCover U x true))).app n)
      obtain ⟨a, rfl⟩ := hz
      refine ⟨(TopCat.toSSet.map (neighborhoodToTrueCoverMember U x)).app n a, ?_⟩
      apply ((TopCat.of X).toSSetObjEquiv n).injective
      ext t
      rfl)

omit [T1Space X] in
@[reassoc (attr := simp)]
lemma neighborhoodToPointExcisionSmallSingularSet_comp_inclusion
    (U : Set X) (x : X) :
    neighborhoodToPointExcisionSmallSingularSet U x ≫
        (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex (TopCat.of X) (pointExcisionCover U x)).ι =
      TopCat.toSSet.map (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.topologicalSubsetInclusion (TopCat.of X) U) := rfl

def neighborhoodToPointExcisionSmallChains (U : Set X) (x : X) :
    (TopCat.toSSet.obj (TopCat.of U)).chainComplex (ModuleCat.of ℚ ℚ) ⟶
      PointExcisionSmallChainComplex U x :=
  SSet.chainComplexMap
    (neighborhoodToPointExcisionSmallSingularSet U x)
    (ModuleCat.of ℚ ℚ)

/-- 由 `U ∖ {x}` 到 `X ∖ {x}` 的包含映射诱导的链映射。 -/
def neighborhoodPointComplementToPointComplementChains (U : Set X) (x : X) :
    (TopCat.toSSet.obj (neighborhoodPointComplementPair U x).snd).chainComplex
        (ModuleCat.of ℚ ℚ) ⟶
      (TopCat.toSSet.obj (_root_.OAI.AlgebraicTopology.LocalHomology.ChartFundamentalClass.Singular.pointComplementPair x).snd).chainComplex (ModuleCat.of ℚ ℚ) :=
  SSet.chainComplexMap
    (TopCat.toSSet.map (neighborhoodPointComplementToPointComplement U x))
    (ModuleCat.of ℚ ℚ)

omit [T1Space X] in
lemma neighborhoodPointComplementToSmall_sSet_square (U : Set X) (x : X) :
    TopCat.toSSet.map (neighborhoodPointComplementToPointComplement U x) ≫
        pointComplementToExcisionSmallSingularSet U x =
      TopCat.toSSet.map (neighborhoodPointComplementPair U x).map ≫
        neighborhoodToPointExcisionSmallSingularSet U x := rfl

omit [T1Space X] in
lemma neighborhoodPointComplementToSmall_chain_square (U : Set X) (x : X) :
    neighborhoodPointComplementToPointComplementChains U x ≫
        pointComplementToExcisionSmallChains U x =
      neighborhoodSubspaceChainMap U x ≫
        neighborhoodToPointExcisionSmallChains U x := by
  let F := (SSet.chainComplexFunctor (ModuleCat ℚ)).obj (ModuleCat.of ℚ ℚ)
  have h := F.congr_map (neighborhoodPointComplementToSmall_sSet_square U x)
  calc
    neighborhoodPointComplementToPointComplementChains U x ≫
        pointComplementToExcisionSmallChains U x =
      F.map (TopCat.toSSet.map (neighborhoodPointComplementToPointComplement U x) ≫
        pointComplementToExcisionSmallSingularSet U x) :=
          (F.map_comp _ _).symm
    _ = F.map (TopCat.toSSet.map (neighborhoodPointComplementPair U x).map ≫
        neighborhoodToPointExcisionSmallSingularSet U x) := h
    _ = neighborhoodSubspaceChainMap U x ≫
        neighborhoodToPointExcisionSmallChains U x := F.map_comp _ _

/-- 从邻域空间对到小链对的链复形箭头之间的态射。 -/
def neighborhoodPairChainsToPointExcisionSmallArrow (U : Set X) (x : X) :
    (_root_.OAI.AlgebraicTopology.Singular.Cohomology.chainPairFunctor ℚ).obj (neighborhoodPointComplementPair U x) ⟶
      pointExcisionSmallChainArrow U x :=
  Arrow.homMk
    (neighborhoodPointComplementToPointComplementChains U x)
    (neighborhoodToPointExcisionSmallChains U x)
    (neighborhoodPointComplementToSmall_chain_square U x)

/-- 邻域空间对到小链的相对商复形的包含映射。 -/
def neighborhoodRelativeToPointExcisionSmallRelativeChainMap (U : Set X) (x : X) :
    (_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainFunctor ℚ).obj (neighborhoodPointComplementPair U x) ⟶
      PointExcisionSmallRelativeChainComplex U x :=
  (Limits.coker (C := _root_.OAI.AlgebraicTopology.Singular.Cohomology.ChainCategory ℚ)).map
    (neighborhoodPairChainsToPointExcisionSmallArrow U x)

omit [T1Space X] in
@[reassoc]
lemma neighborhoodRelativeProjection_comp_toPointExcisionSmall
    (U : Set X) (x : X) :
    neighborhoodRelativeProjection U x ≫
        neighborhoodRelativeToPointExcisionSmallRelativeChainMap U x =
      neighborhoodToPointExcisionSmallChains U x ≫
        pointExcisionSmallRelativeProjection U x :=
  ((coker.π (C := _root_.OAI.AlgebraicTopology.Singular.Cohomology.ChainCategory ℚ)).naturality
    (neighborhoodPairChainsToPointExcisionSmallArrow U x)).symm

omit [T1Space X] in
lemma pointComplementCoverMember_eq_of_avoidsPoint
    (U : Set X) (x : X) {n : ℕ}
    (σ : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex (TopCat.of X) (pointExcisionCover U x) : SSet)
      _⦋n⦌)
    (a : (TopCat.toSSet.obj (_root_.OAI.AlgebraicTopology.LocalHomology.ChartFundamentalClass.Singular.pointComplementPair x).snd) _⦋n⦌)
    (ha : (TopCat.toSSet.map (pointComplementAmbientInclusion x)).app _ a = σ.1) :
    (pointComplementToExcisionSmallSingularSet U x).app _ a = σ := by
  apply Subtype.ext
  have h := congr_app
    (pointComplementToExcisionSmallSingularSet_comp_inclusion U x)
    (Opposite.op (SimplexCategory.mk n))
  exact (ConcreteCategory.congr_hom h a).trans ha

omit [T1Space X] in
lemma neighborhoodCoverMember_eq_of_not_avoidsPoint
    (U : Set X) (x : X) {n : ℕ}
    (σ : (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex (TopCat.of X) (pointExcisionCover U x) : SSet)
      _⦋n⦌)
    (hσ : ¬ PointExcisionSmallSimplex.AvoidsPoint U x σ) :
    (neighborhoodToPointExcisionSmallSingularSet U x).app _
        (PointExcisionSmallSimplex.neighborhoodPreimage U x σ hσ) = σ := by
  apply Subtype.ext
  have h := congr_app
    (neighborhoodToPointExcisionSmallSingularSet_comp_inclusion U x)
    (Opposite.op (SimplexCategory.mk n))
  exact (ConcreteCategory.congr_hom h
    (PointExcisionSmallSimplex.neighborhoodPreimage U x σ hσ)).trans
      (PointExcisionSmallSimplex.neighborhoodPreimage_map U x σ hσ)

omit [T1Space X] in
/-- 从小链到邻域相对链，再回到小链的相对商复形，
所得复合就是典范的小链相对投影。 -/
lemma pointExcisionSmallToNeighborhood_comp_toSmallRelative
    (U : Set X) (x : X) :
    pointExcisionSmallToNeighborhoodRelativeChainMap U x ≫
        neighborhoodRelativeToPointExcisionSmallRelativeChainMap U x =
      pointExcisionSmallRelativeProjection U x := by
  apply HomologicalComplex.hom_ext
  intro n
  change pointExcisionSmallToNeighborhoodRelativeComponent U x n ≫
      (neighborhoodRelativeToPointExcisionSmallRelativeChainMap U x).f n =
    (pointExcisionSmallRelativeProjection U x).f n
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [← Category.assoc, iota_pointExcisionSmallToNeighborhoodRelativeComponent]
  by_cases hσ : PointExcisionSmallSimplex.AvoidsPoint U x σ
  · rw [dite_eq_left hσ, zero_comp]
    symm
    obtain ⟨a, ha⟩ := hσ
    rw [← pointComplementCoverMember_eq_of_avoidsPoint U x σ a ha,
      ← SSet.ι_chainComplexMap_f, Category.assoc]
    have hc := congrArg (fun f ↦ f.f n)
      (cokernel.condition (pointComplementToExcisionSmallChains U x))
    change (pointComplementToExcisionSmallChains U x).f n ≫
      (pointExcisionSmallRelativeProjection U x).f n = 0 at hc
    change (TopCat.toSSet.obj (_root_.OAI.AlgebraicTopology.LocalHomology.ChartFundamentalClass.Singular.pointComplementPair x).snd).ιChainComplex a ≫
      ((pointComplementToExcisionSmallChains U x).f n ≫
        (pointExcisionSmallRelativeProjection U x).f n) = 0
    rw [hc, comp_zero]
  · rw [dite_eq_right hσ, Category.assoc]
    have hc := congrArg (fun f ↦ f.f n)
      (neighborhoodRelativeProjection_comp_toPointExcisionSmall U x)
    change neighborhoodRelativeProjectionComponent U x n ≫
        (neighborhoodRelativeToPointExcisionSmallRelativeChainMap U x).f n =
      (neighborhoodToPointExcisionSmallChains U x).f n ≫
        (pointExcisionSmallRelativeProjection U x).f n at hc
    rw [hc, ← Category.assoc]
    change ((TopCat.toSSet.obj (TopCat.of U)).ιChainComplex
        (PointExcisionSmallSimplex.neighborhoodPreimage U x σ hσ) ≫
      (SSet.chainComplexMap (neighborhoodToPointExcisionSmallSingularSet U x)
        (ModuleCat.of ℚ ℚ)).f n) ≫
      (pointExcisionSmallRelativeProjection U x).f n = _
    rw [SSet.ι_chainComplexMap_f,
      neighborhoodCoverMember_eq_of_not_avoidsPoint U x σ hσ]

omit [T1Space X] in
/-- 将邻域上的链限制到小链复形，再应用显式给出的从小链到相对链的
映射，所得复合就是通常的邻域相对投影。 -/
lemma neighborhoodToPointExcisionSmall_comp_smallToNeighborhood
    (U : Set X) (x : X) :
    neighborhoodToPointExcisionSmallChains U x ≫
        pointExcisionSmallToNeighborhoodRelativeChainMap U x =
      neighborhoodRelativeProjection U x := by
  apply HomologicalComplex.hom_ext
  intro n
  change (neighborhoodToPointExcisionSmallChains U x).f n ≫
      pointExcisionSmallToNeighborhoodRelativeComponent U x n =
    neighborhoodRelativeProjectionComponent U x n
  apply SSet.chainComplex_hom_ext
  intro u
  change ((TopCat.toSSet.obj (TopCat.of U)).ιChainComplex u ≫
      (SSet.chainComplexMap (neighborhoodToPointExcisionSmallSingularSet U x)
        (ModuleCat.of ℚ ℚ)).f n) ≫
      pointExcisionSmallToNeighborhoodRelativeComponent U x n = _
  rw [SSet.ι_chainComplexMap_f]
  let σ := (neighborhoodToPointExcisionSmallSingularSet U x).app _ u
  rw [iota_pointExcisionSmallToNeighborhoodRelativeComponent]
  have hs := congr_app
    (neighborhoodToPointExcisionSmallSingularSet_comp_inclusion U x)
    (Opposite.op (SimplexCategory.mk n))
  have hsu := ConcreteCategory.congr_hom hs u
  by_cases hσ : PointExcisionSmallSimplex.AvoidsPoint U x σ
  · rw [dite_eq_left hσ]
    symm
    obtain ⟨a, ha⟩ := hσ
    exact neighborhoodSimplex_projection_zero_of_ambient_eq U x u a (hsu.symm.trans ha.symm)
  · rw [dite_eq_right hσ]
    congr 1
    apply congrArg (fun z ↦ (TopCat.toSSet.obj (TopCat.of U)).ιChainComplex z)
    apply neighborhoodInclusion_singular_injective U
    exact (PointExcisionSmallSimplex.neighborhoodPreimage_map U x σ hσ).trans hsu

omit [T1Space X] in
/-- 从小相对链到邻域相对链再返回时，这两个显式映射的复合
为恒等映射。 -/
lemma pointExcisionSmallRelativeToNeighborhood_comp_neighborhoodToSmall
    (U : Set X) (x : X) :
    pointExcisionSmallRelativeToNeighborhoodRelativeChainMap U x ≫
        neighborhoodRelativeToPointExcisionSmallRelativeChainMap U x =
      𝟙 (PointExcisionSmallRelativeChainComplex U x) := by
  let : Epi (pointExcisionSmallRelativeProjection U x) := by
    change Epi (colimit.ι
      (parallelPair (pointComplementToExcisionSmallChains U x) 0)
      WalkingParallelPair.one)
    infer_instance
  apply (cancel_epi (pointExcisionSmallRelativeProjection U x)).1
  rw [← Category.assoc, pointExcisionSmallRelativeProjection_comp_toNeighborhood,
    pointExcisionSmallToNeighborhood_comp_toSmallRelative, Category.comp_id]

omit [T1Space X] in
lemma neighborhoodToSmallProjection_comp_toNeighborhood
    (U : Set X) (x : X) :
    (neighborhoodToPointExcisionSmallChains U x ≫
      pointExcisionSmallRelativeProjection U x) ≫
        pointExcisionSmallRelativeToNeighborhoodRelativeChainMap U x =
        neighborhoodRelativeProjection U x := by
  rw [Category.assoc, pointExcisionSmallRelativeProjection_comp_toNeighborhood]
  exact neighborhoodToPointExcisionSmall_comp_smallToNeighborhood U x

omit [T1Space X] in
/-- 从邻域相对链到小相对链再返回时，这两个显式映射的复合
为恒等映射。 -/
lemma neighborhoodToSmall_comp_pointExcisionSmallRelativeToNeighborhood
    (U : Set X) (x : X) :
    neighborhoodRelativeToPointExcisionSmallRelativeChainMap U x ≫
        pointExcisionSmallRelativeToNeighborhoodRelativeChainMap U x =
      𝟙 ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainFunctor ℚ).obj (neighborhoodPointComplementPair U x)) := by
  let : Epi (neighborhoodRelativeProjection U x) := by
    change Epi (colimit.ι
      (parallelPair
        ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.chainPairFunctor ℚ).obj (neighborhoodPointComplementPair U x)).hom 0)
      WalkingParallelPair.one)
    infer_instance
  apply (cancel_epi
    (neighborhoodRelativeProjection U x)).1
  rw [neighborhoodRelativeProjection_comp_toPointExcisionSmall_assoc,
    ← Category.assoc, neighborhoodToSmallProjection_comp_toNeighborhood, Category.comp_id]

/-- 邻域相对链与从属于单点切除覆盖的小链的相对商复形
同构。 -/
def neighborhoodRelativePointExcisionSmallIso (U : Set X) (x : X) :
    (_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainFunctor ℚ).obj (neighborhoodPointComplementPair U x) ≅
      PointExcisionSmallRelativeChainComplex U x where
  hom := neighborhoodRelativeToPointExcisionSmallRelativeChainMap U x
  inv := pointExcisionSmallRelativeToNeighborhoodRelativeChainMap U x
  hom_inv_id := neighborhoodToSmall_comp_pointExcisionSmallRelativeToNeighborhood U x
  inv_hom_id := pointExcisionSmallRelativeToNeighborhood_comp_neighborhoodToSmall U x

omit [T1Space X] in
lemma pointComplementAmbientInclusion_eq_pairMap (x : X) :
    pointComplementAmbientInclusion x = (_root_.OAI.AlgebraicTopology.LocalHomology.ChartFundamentalClass.Singular.pointComplementPair x).map := rfl

/-- 环境空间与单点补集所成空间对的链包含映射，显式写出两个奇异链
复形。 -/
abbrev ambientPointComplementSubspaceChainMap (x : X) :
    (TopCat.toSSet.obj (_root_.OAI.AlgebraicTopology.LocalHomology.ChartFundamentalClass.Singular.pointComplementPair x).snd).chainComplex
        (ModuleCat.of ℚ ℚ) ⟶
      (TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℚ ℚ) :=
  ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.chainPairFunctor ℚ).obj (_root_.OAI.AlgebraicTopology.LocalHomology.ChartFundamentalClass.Singular.pointComplementPair x)).hom

/-- 将单点补集嵌入环境空间所对应的显式奇异链映射。 -/
def pointComplementAmbientChainMap (x : X) :
    (TopCat.toSSet.obj (_root_.OAI.AlgebraicTopology.LocalHomology.ChartFundamentalClass.Singular.pointComplementPair x).snd).chainComplex
        (ModuleCat.of ℚ ℚ) ⟶
      (TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℚ ℚ) :=
  SSet.chainComplexMap (TopCat.toSSet.map (pointComplementAmbientInclusion x))
    (ModuleCat.of ℚ ℚ)

omit [T1Space X] in
lemma pointComplementAmbientChainMap_eq_subspaceChainMap (x : X) :
    pointComplementAmbientChainMap x = ambientPointComplementSubspaceChainMap x := rfl

instance pointComplementAmbientInclusion_mono (x : X) :
    Mono (pointComplementAmbientInclusion x) :=
  (TopCat.mono_iff_injective _).2 fun _ _ h ↦ Subtype.ext h

instance pointComplementAmbientChainMap_mono (x : X) :
    Mono (pointComplementAmbientChainMap x) := by
  dsimp [pointComplementAmbientChainMap, SSet.chainComplexMap,
    SSet.chainComplexFunctor]
  apply +allowSynthFailures Functor.map_mono

instance ambientPointComplementSubspaceChainMap_mono (x : X) :
    Mono (ambientPointComplementSubspaceChainMap x) := by
  rw [← pointComplementAmbientChainMap_eq_subspaceChainMap]
  infer_instance

/-- 环境空间的相对链投影，显式写出其源为绝对链复形。 -/
abbrev ambientPointComplementRelativeProjection (x : X) :
    (TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℚ ℚ) ⟶
      (_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainFunctor ℚ).obj (_root_.OAI.AlgebraicTopology.LocalHomology.ChartFundamentalClass.Singular.pointComplementPair x) :=
  _root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainProjection ℚ (_root_.OAI.AlgebraicTopology.LocalHomology.ChartFundamentalClass.Singular.pointComplementPair x)

omit [T1Space X] in
/-- 从单点补集的链映到小链，再与小链的包含映射复合，所得就是通常的
单点补集的链包含映射。 -/
lemma pointComplementToExcisionSmallChains_comp_ambientInclusion
    (U : Set X) (x : X) :
    pointComplementToExcisionSmallChains U x ≫
        _root_.OAI.AlgebraicTopology.Singular.ExcisionField.coverSmallRationalSingularChainInclusion
          (TopCat.of X) (pointExcisionCover U x) =
      ambientPointComplementSubspaceChainMap x := by
  let F := (SSet.chainComplexFunctor (ModuleCat ℚ)).obj (ModuleCat.of ℚ ℚ)
  calc
    pointComplementToExcisionSmallChains U x ≫
        _root_.OAI.AlgebraicTopology.Singular.ExcisionField.coverSmallRationalSingularChainInclusion
          (TopCat.of X) (pointExcisionCover U x) =
      F.map (pointComplementToExcisionSmallSingularSet U x ≫
        (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex (TopCat.of X) (pointExcisionCover U x)).ι) :=
          (F.map_comp _ _).symm
    _ = F.map (TopCat.toSSet.map (pointComplementAmbientInclusion x)) := by
      rw [pointComplementToExcisionSmallSingularSet_comp_inclusion]
    _ = ambientPointComplementSubspaceChainMap x := by
      rw [pointComplementAmbientInclusion_eq_pairMap]
      rfl

instance pointComplementToExcisionSmallChains_mono (U : Set X) (x : X) :
    Mono (pointComplementToExcisionSmallChains U x) :=
  mono_of_mono_fac
    (pointComplementToExcisionSmallChains_comp_ambientInclusion U x)

/-- 单点补集的链上的恒等映射，其陪域写为环境空间的链对箭头的
左端对象。 -/
def pointComplementChainsToAmbientPairLeft (x : X) :
    (TopCat.toSSet.obj (_root_.OAI.AlgebraicTopology.LocalHomology.ChartFundamentalClass.Singular.pointComplementPair x).snd).chainComplex
        (ModuleCat.of ℚ ℚ) ⟶
      ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.chainPairFunctor ℚ).obj (_root_.OAI.AlgebraicTopology.LocalHomology.ChartFundamentalClass.Singular.pointComplementPair x)).left :=
  𝟙 _

instance pointComplementChainsToAmbientPairLeft_isIso (x : X) :
    IsIso (pointComplementChainsToAmbientPairLeft x) := by
  exact ⟨⟨𝟙 _, Category.comp_id _, Category.comp_id _⟩⟩

omit [T1Space X] in
lemma pointComplementChainsToAmbientPairLeft_comp
    (U : Set X) (x : X) :
    pointComplementChainsToAmbientPairLeft x ≫
        ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.chainPairFunctor ℚ).obj (_root_.OAI.AlgebraicTopology.LocalHomology.ChartFundamentalClass.Singular.pointComplementPair x)).hom =
      pointComplementToExcisionSmallChains U x ≫
        _root_.OAI.AlgebraicTopology.Singular.ExcisionField.coverSmallRationalSingularChainInclusion
          (TopCat.of X) (pointExcisionCover U x) := by
  change 𝟙 _ ≫ ambientPointComplementSubspaceChainMap x = _
  exact (pointComplementToExcisionSmallChains_comp_ambientInclusion U x).symm

/-- 从单点切除的小链对到环境空间与单点补集所对应的链对的
箭头态射。 -/
def pointExcisionSmallToAmbientPairArrow (U : Set X) (x : X) :
    pointExcisionSmallChainArrow U x ⟶
      (_root_.OAI.AlgebraicTopology.Singular.Cohomology.chainPairFunctor ℚ).obj (_root_.OAI.AlgebraicTopology.LocalHomology.ChartFundamentalClass.Singular.pointComplementPair x) :=
  Arrow.homMk
    (pointComplementChainsToAmbientPairLeft x)
    (_root_.OAI.AlgebraicTopology.Singular.ExcisionField.coverSmallRationalSingularChainInclusion
      (TopCat.of X) (pointExcisionCover U x))
    (pointComplementChainsToAmbientPairLeft_comp U x)

/-- 从单点切除的小链的相对商复形到环境空间的相对链的映射。 -/
def pointExcisionSmallRelativeToAmbientRelativeChainMap (U : Set X) (x : X) :
    PointExcisionSmallRelativeChainComplex U x ⟶
      (_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainFunctor ℚ).obj (_root_.OAI.AlgebraicTopology.LocalHomology.ChartFundamentalClass.Singular.pointComplementPair x) :=
  (Limits.coker (C := _root_.OAI.AlgebraicTopology.Singular.Cohomology.ChainCategory ℚ)).map
    (pointExcisionSmallToAmbientPairArrow U x)

omit [T1Space X] in
@[reassoc]
lemma pointExcisionSmallRelativeProjection_comp_toAmbient
    (U : Set X) (x : X) :
    pointExcisionSmallRelativeProjection U x ≫
        pointExcisionSmallRelativeToAmbientRelativeChainMap U x =
      _root_.OAI.AlgebraicTopology.Singular.ExcisionField.coverSmallRationalSingularChainInclusion
          (TopCat.of X) (pointExcisionCover U x) ≫
        ambientPointComplementRelativeProjection x :=
  ((coker.π (C := _root_.OAI.AlgebraicTopology.Singular.Cohomology.ChainCategory ℚ)).naturality
    (pointExcisionSmallToAmbientPairArrow U x)).symm

/-- 单点切除中用到的两个余核短复形之间的态射。 -/
def pointExcisionSmallToAmbientCokernelSequenceHom (U : Set X) (x : X) :
    ShortComplex.cokernelSequence (pointComplementToExcisionSmallChains U x) ⟶
      ShortComplex.cokernelSequence
        (ambientPointComplementSubspaceChainMap x) :=
  ShortComplex.homMk
    (pointComplementChainsToAmbientPairLeft x)
    (_root_.OAI.AlgebraicTopology.Singular.ExcisionField.coverSmallRationalSingularChainInclusion
      (TopCat.of X) (pointExcisionCover U x))
    (pointExcisionSmallRelativeToAmbientRelativeChainMap U x)
    (pointComplementChainsToAmbientPairLeft_comp U x)
    (pointExcisionSmallRelativeProjection_comp_toAmbient U x).symm

omit [T1Space X] in
lemma pointExcisionSmallCokernelSequence_shortExact (U : Set X) (x : X) :
    (ShortComplex.cokernelSequence
      (pointComplementToExcisionSmallChains U x)).ShortExact where
  exact := ShortComplex.cokernelSequence_exact _
  mono_f := by
    change Mono (pointComplementToExcisionSmallChains U x)
    infer_instance
  epi_g := by infer_instance

omit [T1Space X] in
lemma ambientPointComplementCokernelSequence_shortExact (x : X) :
    (ShortComplex.cokernelSequence
      (ambientPointComplementSubspaceChainMap x)).ShortExact where
  exact := ShortComplex.cokernelSequence_exact _
  mono_f := by
    change Mono (ambientPointComplementSubspaceChainMap x)
    infer_instance
  epi_g := by infer_instance

omit [T1Space X] in
lemma pointComplementChainsToAmbientPairLeft_quasiIso (x : X) :
    QuasiIso (pointComplementChainsToAmbientPairLeft x) :=
  inferInstance

/-- 当单点切除所用的两个集合均为开集且覆盖环境空间时，
小链的相对商复形与环境空间的相对链复形拟同构。 -/
theorem pointExcisionSmallRelativeToAmbient_quasiIso
    (U : Set X) (x : X) (hU : IsOpen U) (hx : x ∈ U) :
    QuasiIso (pointExcisionSmallRelativeToAmbientRelativeChainMap U x) := by
  let e := _root_.OAI.AlgebraicTopology.Singular.ExcisionField.coverSmallRationalChainHomotopyEquiv_of_openCover
    (TopCat.of X) (pointExcisionCover U x)
      (pointExcisionCover_isOpen U x hU) (pointExcisionCover_iUnion U x hx)
  have hsmall : QuasiIso e.hom := e.quasiIso_hom
  rw [_root_.OAI.AlgebraicTopology.Singular.ExcisionField.coverSmallRationalChainHomotopyEquiv_of_openCover_hom] at hsmall
  exact HomologicalComplex.HomologySequence.quasiIso_τ₃
    (pointExcisionSmallToAmbientCokernelSequenceHom U x)
    (pointExcisionSmallCokernelSequence_shortExact U x)
    (ambientPointComplementCokernelSequence_shortExact x)
    (pointComplementChainsToAmbientPairLeft_quasiIso x)
    hsmall

/-- 将邻域嵌入环境空间的包含映射所诱导的通常链映射。 -/
def neighborhoodAmbientChainMap (U : Set X) :
    (TopCat.toSSet.obj (TopCat.of U)).chainComplex (ModuleCat.of ℚ ℚ) ⟶
      (TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℚ ℚ) :=
  SSet.chainComplexMap
    (TopCat.toSSet.map (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.topologicalSubsetInclusion (TopCat.of X) U))
    (ModuleCat.of ℚ ℚ)

omit [T1Space X] in
lemma neighborhoodToPointExcisionSmallChains_comp_ambientInclusion
    (U : Set X) (x : X) :
    neighborhoodToPointExcisionSmallChains U x ≫
        _root_.OAI.AlgebraicTopology.Singular.ExcisionField.coverSmallRationalSingularChainInclusion
          (TopCat.of X) (pointExcisionCover U x) =
      neighborhoodAmbientChainMap U := by
  let F := (SSet.chainComplexFunctor (ModuleCat ℚ)).obj (ModuleCat.of ℚ ℚ)
  calc
    neighborhoodToPointExcisionSmallChains U x ≫
        _root_.OAI.AlgebraicTopology.Singular.ExcisionField.coverSmallRationalSingularChainInclusion
          (TopCat.of X) (pointExcisionCover U x) =
      F.map (neighborhoodToPointExcisionSmallSingularSet U x ≫
        (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.coverSmallSingularSubcomplex (TopCat.of X) (pointExcisionCover U x)).ι) :=
          (F.map_comp _ _).symm
    _ = F.map (TopCat.toSSet.map
        (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.topologicalSubsetInclusion (TopCat.of X) U)) := by
      rw [neighborhoodToPointExcisionSmallSingularSet_comp_inclusion]
    _ = neighborhoodAmbientChainMap U := rfl

omit [T1Space X] in
@[reassoc]
lemma neighborhoodRelativeProjection_comp_ambientRelativeMap
    (U : Set X) (x : X) :
    neighborhoodRelativeProjection U x ≫
        (_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainFunctor ℚ).map (neighborhoodPointComplementPairMap U x) =
      neighborhoodAmbientChainMap U ≫
        ambientPointComplementRelativeProjection x := by
  exact ((coker.π (C := _root_.OAI.AlgebraicTopology.Singular.Cohomology.ChainCategory ℚ)).naturality
    ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.chainPairFunctor ℚ).map (neighborhoodPointComplementPairMap U x))).symm

omit [T1Space X] in
lemma neighborhoodToSmallProjection_comp_toAmbient
    (U : Set X) (x : X) :
    (neighborhoodToPointExcisionSmallChains U x ≫
        pointExcisionSmallRelativeProjection U x) ≫
      pointExcisionSmallRelativeToAmbientRelativeChainMap U x =
        neighborhoodAmbientChainMap U ≫
          ambientPointComplementRelativeProjection x := by
  rw [Category.assoc, pointExcisionSmallRelativeProjection_comp_toAmbient,
    ← Category.assoc, neighborhoodToPointExcisionSmallChains_comp_ambientInclusion]

omit [T1Space X] in
/-- 将邻域空间对所诱导的映射经单点切除的小相对链分解，所得即为
相对链复形之间的典范映射。 -/
lemma neighborhoodToSmallRelative_comp_smallRelativeToAmbient
    (U : Set X) (x : X) :
    neighborhoodRelativeToPointExcisionSmallRelativeChainMap U x ≫
        pointExcisionSmallRelativeToAmbientRelativeChainMap U x =
      (_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainFunctor ℚ).map (neighborhoodPointComplementPairMap U x) := by
  let : Epi (neighborhoodRelativeProjection U x) := by
    change Epi (colimit.ι
      (parallelPair
        ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.chainPairFunctor ℚ).obj (neighborhoodPointComplementPair U x)).hom 0)
      WalkingParallelPair.one)
    infer_instance
  apply (cancel_epi (neighborhoodRelativeProjection U x)).1
  rw [neighborhoodRelativeProjection_comp_toPointExcisionSmall_assoc,
    ← Category.assoc, neighborhoodToSmallProjection_comp_toAmbient,
    neighborhoodRelativeProjection_comp_ambientRelativeMap]

/-- 开邻域的包含映射在删去指定点所定义的相对链
复形之间诱导拟同构。 -/
theorem neighborhoodPointComplement_relativeChainMap_quasiIso
    (U : Set X) (x : X) (hU : IsOpen U) (hx : x ∈ U) :
    QuasiIso
      ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainFunctor ℚ).map (neighborhoodPointComplementPairMap U x)) := by
  let : IsIso (neighborhoodRelativeToPointExcisionSmallRelativeChainMap U x) :=
    (neighborhoodRelativePointExcisionSmallIso U x).isIso_hom
  let : QuasiIso (pointExcisionSmallRelativeToAmbientRelativeChainMap U x) :=
    pointExcisionSmallRelativeToAmbient_quasiIso U x hU hx
  rw [← neighborhoodToSmallRelative_comp_smallRelativeToAmbient]
  infer_instance

/-- 开邻域的包含映射在相对同调上诱导的映射是双射。 -/
theorem neighborhoodPointComplement_relativeHomologyMap_bijective
    (U : Set X) (x : X) (hU : IsOpen U) (hx : x ∈ U) (n : ℕ) :
    Function.Bijective
      (_root_.OAI.AlgebraicTopology.Singular.CohomologyTo.relativeHomologyMap ℚ n (neighborhoodPointComplementPairMap U x)) := by
  let : QuasiIso
      ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainFunctor ℚ).map (neighborhoodPointComplementPairMap U x)) :=
    neighborhoodPointComplement_relativeChainMap_quasiIso U x hU hx
  have hIso : IsIso ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeHomologyFunctor ℚ n).map
      (neighborhoodPointComplementPairMap U x)) := by
    change IsIso (HomologicalComplex.homologyMap
      ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainFunctor ℚ).map (neighborhoodPointComplementPairMap U x)) n)
    infer_instance
  exact (ConcreteCategory.isIso_iff_bijective _).mp hIso

/-- 特别地，开邻域的包含映射在相对同调上诱导满射。 -/
theorem neighborhoodPointComplement_relativeHomologyMap_surjective
    (U : Set X) (x : X) (hU : IsOpen U) (hx : x ∈ U) (n : ℕ) :
    Function.Surjective
      (_root_.OAI.AlgebraicTopology.Singular.CohomologyTo.relativeHomologyMap ℚ n (neighborhoodPointComplementPairMap U x)) :=
  (neighborhoodPointComplement_relativeHomologyMap_bijective U x hU hx n).2

end
end

end

end OAI.AlgebraicTopology.Singular.RelativePairExcision
