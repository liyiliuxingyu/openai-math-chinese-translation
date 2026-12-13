/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import HodgeConjecture.Mathlib.Algebra.Homology.Notation

import HodgeConjecture.Definitions.AlgebraicTopology.Sheaf.CohomologyStalkVanishing

namespace OAI.AlgebraicTopology.Sheaf.CohomologyStalkIs

open _root_.TopCat
open _root_.TopCat.Presheaf
open _root_.TopCat.Sheaf

/-!
# 由共尾的局部截面计算推出上同调层的茎为零

本文件中的引理涉及以下模块中的定义。
`HodgeConjecture.Definitions.AlgebraicTopology.Sheaf.CohomologyStalkVanishing`。
-/

/-! ### 仅用于证明的构造 -/

noncomputable section

open _root_.CategoryTheory Limits _root_.TopologicalSpace Opposite _root_.HomologicalComplex

universe u

section
namespace TopCat
open _root_.TopCat

open _root_.OAI.AlgebraicTopology.Singular

variable (X : TopCat.{u}) (K : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℤ)

/-- 设 `K` 为拓扑空间 `X` 上的阿贝尔群层的上链复形，且 `x
∈ X`。预层 `U ↦ H^n(K(U))` 在 `x` 处的茎与
上同调层 `H^n(K)` 在该点的茎自然同构。这里给出这个同构，两个群均可与 `H^n(K_x)` 等同。 -/
def sectionCohomologyPresheafStalkIso (n : ℤ) (x : X) :
    (Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (_root_.OAI.AlgebraicTopology.Sheaf.CohomologyStalkVanishing.TopCat.sectionCohomologyPresheaf X K n) ≅
      (_root_.OAI.AlgebraicTopology.Sheaf.HomologySection.Singular.additiveSheafStalkFunctor X x).obj (K.homology n) :=
  let S : ShortComplex (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :=
    K.sc n
  let P : ShortComplex ((Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u}) :=
    (((forget AddCommGrpCat.{u} X).mapHomologicalComplex ℤᵘᵖ).obj K).sc n
  (P.mapHomologyIso (_root_.OAI.AlgebraicTopology.Sheaf.HomologySection.Singular.additivePresheafStalkFunctor X x)).symm ≪≫
    S.mapHomologyIso (_root_.OAI.AlgebraicTopology.Sheaf.HomologySection.Singular.additiveSheafStalkFunctor X x)

end TopCat
end

end

noncomputable section

open _root_.CategoryTheory Limits _root_.TopologicalSpace Opposite _root_.HomologicalComplex

universe u

namespace TopCat
open _root_.TopCat
namespace Presheaf
open _root_.TopCat
open _root_.TopCat.Presheaf

variable {X : TopCat.{u}}

/-- 若预层在一族共尾的小邻域上的截面均为零，则其在该点的茎为零。 -/
lemma isZero_stalk_of_cofinal_sections
    (P : Presheaf AddCommGrpCat.{u} X) (x : X)
    (hlocal : ∀ (U : Opens X), x ∈ U →
      ∃ (V : Opens X), V ≤ U ∧ x ∈ V ∧ IsZero (P.obj (op V))) :
    IsZero (P.stalk x) := by
  rw [AddCommGrpCat.isZero_iff_subsingleton]
  suffices h : ∀ a : P.stalk x, a = 0 from ⟨fun a b => (h a).trans (h b).symm⟩
  intro a
  obtain ⟨U, hxU, s, rfl⟩ := P.exists_germ_eq a
  obtain ⟨V, hVU, hxV, hV⟩ := hlocal U hxU
  let := AddCommGrpCat.subsingleton_of_isZero hV
  have hs : P.map (homOfLE hVU).op s = 0 := Subsingleton.elim _ _
  rw [← P.germ_res_apply (homOfLE hVU) x hxV, hs, map_zero]

end Presheaf
end TopCat

section
namespace TopCat
open _root_.TopCat

open _root_.OAI.AlgebraicTopology.Singular

variable (X : TopCat.{u}) (K : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℤ)

/-- 以局部计算结果为假设，由一族共尾的小开集上的截面复形
推出上同调层的茎为零。 -/
lemma cohomologySheaf_stalk_isZero_of_cofinal_sections (n : ℤ) (x : X)
    (hlocal : ∀ (U : Opens X), x ∈ U →
      ∃ (V : Opens X), V ≤ U ∧ x ∈ V ∧
        IsZero ((((_root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation X V).mapHomologicalComplex ℤᵘᵖ).obj K).homology n)) :
    IsZero ((_root_.OAI.AlgebraicTopology.Sheaf.HomologySection.Singular.additiveSheafStalkFunctor X x).obj (K.homology n)) := by
  apply (sectionCohomologyPresheafStalkIso X K n x).isZero_iff.mp
  apply _root_.OAI.AlgebraicTopology.Sheaf.CohomologyStalkIs.TopCat.Presheaf.isZero_stalk_of_cofinal_sections
  intro U hxU
  obtain ⟨V, hVU, hxV, hV⟩ := hlocal U hxU
  exact ⟨V, hVU, hxV, (_root_.OAI.AlgebraicTopology.Sheaf.CohomologyStalkVanishing.TopCat.sectionCohomologyPresheafOnOpenIso X K n V).isZero_iff.mp hV⟩

/-- 若每一点都满足上述共尾邻域上的局部计算条件，
则上同调层在整个空间上为零。 -/
lemma cohomologySheaf_isZero_of_cofinal_sections (n : ℤ)
    (hlocal : ∀ (x : X) (U : Opens X), x ∈ U →
      ∃ (V : Opens X), V ≤ U ∧ x ∈ V ∧
        IsZero ((((_root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation X V).mapHomologicalComplex ℤᵘᵖ).obj K).homology n)) :
    IsZero (K.homology n) := by
  exact (isZero_iff_stalkFunctor_obj_isZero _).mpr fun x =>
    cohomologySheaf_stalk_isZero_of_cofinal_sections X K n x (hlocal x)

/-- 若映射在一族共尾的小开集的截面上均给出拟同构，则它是层复形的
拟同构。证明使用映射锥。 -/
lemma quasiIso_of_cofinal_section_quasiIso
    {K L : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℤ} (f : K ⟶ L)
    (hlocal : ∀ (x : X) (U : Opens X), x ∈ U →
      ∃ (V : Opens X), V ≤ U ∧ x ∈ V ∧
        QuasiIso (((_root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation X V).mapHomologicalComplex ℤᵘᵖ).map f)) :
    QuasiIso f := by
  apply _root_.OAI.AlgebraicTopology.Sheaf.FlasqueQuasiIso.TopCat.IsFlasque.BoundedBelowComplex.quasiIso_of_mappingCone_acyclic
  intro n
  rw [exactAt_iff_isZero_homology]
  apply cohomologySheaf_isZero_of_cofinal_sections
  intro x U hxU
  obtain ⟨V, hVU, hxV, hV⟩ := hlocal x U hxU
  refine ⟨V, hVU, hxV, ?_⟩
  let F := _root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation X V
  have h := _root_.OAI.AlgebraicTopology.Sheaf.FlasqueQuasiIso.TopCat.IsFlasque.BoundedBelowComplex.mappingCone_acyclic_of_quasiIso
    ((F.mapHomologicalComplex ℤᵘᵖ).map f) n
  exact (homologyMapIso (CochainComplex.mappingCone.mapHomologicalComplexIso f F) n).isZero_iff.mpr
    h.isZero_homology

end TopCat
end

end

end OAI.AlgebraicTopology.Sheaf.CohomologyStalkIs
