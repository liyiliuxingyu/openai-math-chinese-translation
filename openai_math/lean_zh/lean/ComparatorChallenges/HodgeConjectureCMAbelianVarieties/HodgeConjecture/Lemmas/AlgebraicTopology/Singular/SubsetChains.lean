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

import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Excision.CoverSmall

namespace OAI.AlgebraicTopology.Singular.SubsetChains

/-!
# 子空间的奇异链

空间的一个奇异单纯形可经由某个子空间分解，当且仅当它的拓扑像
包含于该子空间。由于包含映射是单射，这样的分解是唯一的。
本文件将这一观察落实为所需的映射。若到奇异单纯集的一个单纯映射
所表示的每个单纯形的像都落在该子空间中，则该映射可提升到此子空间，
单个单纯形也可同样提升。

逐次来看，所得提升是子空间的整系数链包含映射的收缩，
故此包含映射在每个次数上都是分裂单态射，从而具有左消去性。
-/

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open scoped Simplicial

section
section

/-- 一个奇异单纯形可经由某子空间分解，当且仅当它的拓扑像
包含于该子空间。 -/
lemma singularSimplex_mem_range_subset
    (X : TopCat.{0}) (s : Set X) {n : SimplexCategoryᵒᵖ}
    (x : (TopCat.toSSet.obj X).obj n) :
    x ∈ (SSet.Subcomplex.range
        (TopCat.toSSet.map (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.topologicalSubsetInclusion X s))).obj n ↔
      Set.range (X.toSSetObjEquiv n x) ⊆ s := by
  constructor
  · rintro ⟨y, rfl⟩ _ ⟨t, rfl⟩
    exact (TopCat.of s).toSSetObjEquiv n y t |>.2
  · intro h
    let f : C(Convexity.StdSimplex ℝ (Fin (n.unop.len + 1)), TopCat.of s) :=
      ⟨fun t ↦ ⟨X.toSSetObjEquiv n x t, h ⟨t, rfl⟩⟩,
        Continuous.subtype_mk (X.toSSetObjEquiv n x).continuous _⟩
    refine ⟨((TopCat.of s).toSSetObjEquiv n).symm f, ?_⟩
    apply (X.toSSetObjEquiv n).injective
    ext t
    rfl

/-- 若到奇异单纯集的单纯映射所表示的每个连续单纯形的像
都落在某个拓扑子空间中，则此映射可提升到该子空间。 -/
def singularSimplicialMapLiftToSubset
    (X : SSet.{0}) (Y : TopCat.{0}) (s : Set Y)
    (f : X ⟶ TopCat.toSSet.obj Y)
    (hf : ∀ (n : SimplexCategoryᵒᵖ) (x : X.obj n),
      Set.range (Y.toSSetObjEquiv n (f.app n x)) ⊆ s) :
    X ⟶ TopCat.toSSet.obj (TopCat.of s) where
  app n := ↾ fun x ↦
    ((TopCat.of s).toSSetObjEquiv n).symm
      ⟨fun t ↦ ⟨Y.toSSetObjEquiv n (f.app n x) t,
          hf n x ⟨t, rfl⟩⟩,
        Continuous.subtype_mk
          (Y.toSSetObjEquiv n (f.app n x)).continuous _⟩
  naturality n m g := by
    ext x
    apply ((TopCat.of s).toSSetObjEquiv m).injective
    apply ContinuousMap.ext
    intro t
    apply Subtype.ext
    change (Y.toSSetObjEquiv m (f.app m (X.map g x))) t =
      (Y.toSSetObjEquiv m
        ((TopCat.toSSet.obj Y).map g (f.app n x))) t
    have h := ConcreteCategory.congr_hom (f.naturality g) x
    apply_fun fun z ↦ Y.toSSetObjEquiv m z t at h
    simpa only [ConcreteCategory.comp_apply] using h

@[reassoc (attr := simp)]
lemma singularSimplicialMapLiftToSubset_comp_inclusion
    (X : SSet.{0}) (Y : TopCat.{0}) (s : Set Y)
    (f : X ⟶ TopCat.toSSet.obj Y)
    (hf : ∀ (n : SimplexCategoryᵒᵖ) (x : X.obj n),
      Set.range (Y.toSSetObjEquiv n (f.app n x)) ⊆ s) :
    singularSimplicialMapLiftToSubset X Y s f hf ≫
        TopCat.toSSet.map (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.topologicalSubsetInclusion Y s) = f := rfl

/-- 两个到拓扑子空间的映射若与子空间包含映射复合后相等，
则它们本身相等。 -/
lemma singularSimplicialMapToSubset_ext
    (X : SSet.{0}) (Y : TopCat.{0}) (s : Set Y)
    (f g : X ⟶ TopCat.toSSet.obj (TopCat.of s))
    (h : f ≫ TopCat.toSSet.map (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.topologicalSubsetInclusion Y s) =
      g ≫ TopCat.toSSet.map (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.topologicalSubsetInclusion Y s)) : f = g := by
  ext n x
  apply ((TopCat.of s).toSSetObjEquiv n).injective
  apply ContinuousMap.ext
  intro t
  apply Subtype.ext
  have hx := congrArg (fun k : X ⟶ TopCat.toSSet.obj Y ↦ k.app n x) h
  exact congrArg (fun z ↦ Y.toSSetObjEquiv n z t) hx

/-- 将像落在某个子空间中的奇异单纯形视为该子空间
的一个单纯形。 -/
def singularSimplexLiftToSubset
    (X : TopCat.{0}) (s : Set X) {n : SimplexCategoryᵒᵖ}
    (x : (TopCat.toSSet.obj X).obj n)
    (hx : Set.range (X.toSSetObjEquiv n x) ⊆ s) :
    (TopCat.toSSet.obj (TopCat.of s)).obj n :=
  ((TopCat.of s).toSSetObjEquiv n).symm
    ⟨fun t ↦ ⟨X.toSSetObjEquiv n x t, hx ⟨t, rfl⟩⟩,
      Continuous.subtype_mk (X.toSSetObjEquiv n x).continuous _⟩

@[simp]
lemma singularSimplexLiftToSubset_comp_inclusion
    (X : TopCat.{0}) (s : Set X) {n : SimplexCategoryᵒᵖ}
    (x : (TopCat.toSSet.obj X).obj n)
    (hx : Set.range (X.toSSetObjEquiv n x) ⊆ s) :
    (TopCat.toSSet.map (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.topologicalSubsetInclusion X s)).app n
      (singularSimplexLiftToSubset X s x hx) = x := rfl

open scoped Classical in
/-- 沿拓扑子空间的包含映射逐次给出整系数奇异链的
收缩。它将像不完全包含于该子空间的单纯形送至零。 -/
def singularSubsetIntegralChainRetractionComponent
    (X : TopCat.{0}) (s : Set X) (n : ℕ) :
    ((TopCat.toSSet.obj X).chainComplex (AddCommGrpCat.of ℤ)).X n ⟶
      ((TopCat.toSSet.obj (TopCat.of s)).chainComplex
        (AddCommGrpCat.of ℤ)).X n :=
  (TopCat.toSSet.obj X).isColimitChainComplexXCofan
    (AddCommGrpCat.of ℤ) n |>.desc
      (Cofan.mk _ (fun x ↦
        if hx : Set.range ((X.toSSetObjEquiv _ x)) ⊆ s then
          (TopCat.toSSet.obj (TopCat.of s)).ιChainComplex
            (singularSimplexLiftToSubset X s x hx)
        else 0))

set_option backward.isDefEq.respectTransparency false in
lemma singularSubsetIntegralChainInclusion_comp_retraction
    (X : TopCat.{0}) (s : Set X) (n : ℕ) :
    (SSet.chainComplexMap
        (TopCat.toSSet.map (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.topologicalSubsetInclusion X s))
        (AddCommGrpCat.of ℤ)).f n ≫
      singularSubsetIntegralChainRetractionComponent X s n = 𝟙 _ := by
  apply (TopCat.toSSet.obj (TopCat.of s)).chainComplex_hom_ext
  intro x
  rw [← Category.assoc, SSet.ι_chainComplexMap_f]
  change ((TopCat.toSSet.obj X).chainComplexXCofan
      (AddCommGrpCat.of ℤ) n).inj
        ((TopCat.toSSet.map (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.topologicalSubsetInclusion X s)).app _ x) ≫
      singularSubsetIntegralChainRetractionComponent X s n = _
  have hx : Set.range (X.toSSetObjEquiv _
      ((TopCat.toSSet.map (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.topologicalSubsetInclusion X s)).app _ x)) ⊆ s := by
    rintro _ ⟨t, rfl⟩
    exact ((TopCat.of s).toSSetObjEquiv _ x t).2
  simp [singularSubsetIntegralChainRetractionComponent, hx]
  congr

/-- 拓扑子空间的整系数奇异链逐次单射到环境空间的
奇异链中。 -/
lemma singularSubsetIntegralChainInclusionComponent_mono
    (X : TopCat.{0}) (s : Set X) (n : ℕ) :
    Mono ((SSet.chainComplexMap
      (TopCat.toSSet.map (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.topologicalSubsetInclusion X s))
      (AddCommGrpCat.of ℤ)).f n) := by
  constructor
  intro Z f g h
  let inc := (SSet.chainComplexMap
    (TopCat.toSSet.map (_root_.OAI.AlgebraicTopology.Singular.ExcisionCoverSmall.topologicalSubsetInclusion X s))
    (AddCommGrpCat.of ℤ)).f n
  let ret := singularSubsetIntegralChainRetractionComponent X s n
  have hret : inc ≫ ret = 𝟙 _ :=
    singularSubsetIntegralChainInclusion_comp_retraction X s n
  calc
    f = (f ≫ inc) ≫ ret := by rw [Category.assoc, hret, Category.comp_id]
    _ = (g ≫ inc) ≫ ret := by rw [h]
    _ = g := by rw [Category.assoc, hret, Category.comp_id]

end
end

end

end OAI.AlgebraicTopology.Singular.SubsetChains
