/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import HodgeConjecture.Mathlib.Algebra.Homology.Notation

import HodgeConjecture.Lemmas.AlgebraicTopology.Sheaf.CohomologyStalkVanishing
import HodgeConjecture.Lemmas.AlgebraicTopology.Sheaf.OpenRestriction
import HodgeConjecture.Lemmas.AlgebraicTopology.Sheaf.FlasqueLowestCohomology

namespace OAI.AlgebraicTopology.Sheaf.OpenRestrictedVanishing

open _root_.TopCat
open _root_.TopCat.Sheaf

/-!
# 开子集上的局部消失性与限制后的截面复形

共尾计算在原环境空间的开集上进行。
借助像与原像的恒等式，可将这些截面复形与
限制到开集的层复形的截面等同。因而，对于下有界
松层复形，低次的局部消失性推出该开集上
截面的低次上同调消失。
-/

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.TopologicalSpace Opposite

universe u

section
namespace TopCat
open _root_.TopCat

variable (X : TopCat.{u}) (K : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℤ)
  (U : Opens X)

/-- 在环境空间中对 `U` 中各点所做的共尾计算，推出
限制后的复形的上同调层消失。 -/
theorem openRestriction_homology_isZero_of_cofinal_sections (n : ℤ)
    (hlocal : ∀ (x : X), x ∈ U → ∀ (V : Opens X), x ∈ V →
      ∃ W : Opens X, W ≤ V ∧ x ∈ W ∧
        IsZero ((((_root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation X W).mapHomologicalComplex ℤᵘᵖ).obj K).homology n)) :
    IsZero ((((U.isOpenEmbedding.sheafPullback AddCommGrpCat.{u}).mapHomologicalComplex
      ℤᵘᵖ).obj K).homology n) := by
  apply _root_.OAI.AlgebraicTopology.Sheaf.CohomologyStalkIs.TopCat.cohomologySheaf_isZero_of_cofinal_sections
  intro x V hxV
  let V' := U.isOpenEmbedding.functor.obj V
  have hxV' : x.1 ∈ V' := ⟨x, hxV, rfl⟩
  obtain ⟨W, hWV', hxW, hW⟩ := hlocal x.1 x.2 V' hxV'
  let W' := (Opens.map U.inclusion').obj W
  have hWU : W ≤ U := by
    intro y hy
    obtain ⟨v, _, hv⟩ := hWV' hy
    exact hv ▸ v.2
  have he : U.isOpenEmbedding.functor.obj W' = W := by
    rw [Opens.functor_map_eq_inf, inf_eq_left.mpr hWU]
  refine ⟨W', ?_, hxW, ?_⟩
  · intro y hy
    obtain ⟨v, hv, hvy⟩ := hWV' hy
    exact (Subtype.ext hvy : v = y) ▸ hv
  · change IsZero ((((_root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation X (U.isOpenEmbedding.functor.obj W')).mapHomologicalComplex
      ℤᵘᵖ).obj K).homology n)
    rwa [he]

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- 对于下有界松层复形，`U` 上的低次局部消失性
推出 `U` 上截面复形的相应上同调消失。 -/
theorem sectionCohomology_isZero_of_cofinal_lower_vanishing (N n : ℤ) [K.IsStrictlyGE N]
    (hflasque : ∀ j, (K.X j).IsFlasque)
    (hlocal : ∀ j : ℤ, j ≤ n → ∀ (x : X), x ∈ U → ∀ (V : Opens X), x ∈ V →
      ∃ W : Opens X, W ≤ V ∧ x ∈ W ∧
        IsZero ((((_root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation X W).mapHomologicalComplex ℤᵘᵖ).obj K).homology j)) :
    IsZero ((((_root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation X U).mapHomologicalComplex ℤᵘᵖ).obj K).homology n) := by
  let L := ((U.isOpenEmbedding.sheafPullback AddCommGrpCat.{u}).mapHomologicalComplex
    ℤᵘᵖ).obj K
  have hL (j : ℤ) (hj : j ≤ n) : IsZero (L.homology j) :=
    openRestriction_homology_isZero_of_cofinal_sections X K U j (hlocal j hj)
  have hLF (j : ℤ) : (L.X j).IsFlasque := by
    let := hflasque j
    exact _root_.OAI.AlgebraicTopology.Sheaf.OpenRestriction.TopCat.openSheafRestriction_isFlasque X U (K.X j)
  let e := _root_.OAI.AlgebraicTopology.Sheaf.FlasqueLowestCohomology.TopCat.lowestSectionCohomologyIso (TopCat.of U) L N n
    (fun j hj => hL j hj.le) hLF ⊤
  have hzero := ((_root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation (TopCat.of U) ⊤).map_isZero (hL n le_rfl)).of_iso e
  change IsZero ((((_root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation X (U.isOpenEmbedding.functor.obj ⊤)).mapHomologicalComplex
    ℤᵘᵖ).obj K).homology n) at hzero
  rwa [Opens.isOpenEmbedding_obj_top] at hzero

end TopCat
end

end

end OAI.AlgebraicTopology.Sheaf.OpenRestrictedVanishing
