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
import HodgeConjecture.Mathlib.Algebra.Homology.Notation

import HodgeConjecture.Lemmas.AlgebraicTopology.Sheaf.FlasqueBoundedBelow
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone

import Mathlib.Algebra.Homology.HomotopyCategory.Plus

namespace OAI.AlgebraicTopology.Sheaf.FlasqueQuasiIso

open _root_.TopCat
open _root_.TopCat.Presheaf
open _root_.TopCat.Presheaf.IsFlasque
open _root_.TopCat.Sheaf
open _root_.TopCat.Sheaf.IsFlasque

/-!
# 整体截面与松层复形的拟同构

本文件将 `Sheaf.FlasqueBoundedBelow` 中关于正合复形的结果推广到态射。
下有界松层复形之间的拟同构在取整体截面后仍为拟同构。
证明将正合复形定理应用于映射锥。
-/

noncomputable section

open _root_.CategoryTheory Limits Opposite _root_.TopologicalSpace
open _root_.CategoryTheory.Pretriangulated

universe u

namespace TopCat
open _root_.TopCat
namespace Presheaf
open _root_.TopCat
open _root_.TopCat.Presheaf
namespace IsFlasque
open _root_.TopCat
open _root_.TopCat.Presheaf
open _root_.TopCat.Presheaf.IsFlasque

variable {X : TopCat.{u}}

/-- 松性在同构下不变。 -/
lemma of_iso {F G : TopCat.Presheaf AddCommGrpCat.{u} X} (e : F ≅ G) [G.IsFlasque] :
    F.IsFlasque where
  epi {U V} i := by
    have hmap : F.map i =
        e.hom.app U ≫ G.map i ≫ e.inv.app V := by
      apply (cancel_mono (e.hom.app V)).1
      simpa only [Category.assoc, e.inv_hom_id_app, Category.comp_id] using
        e.hom.naturality i
    rw [hmap]
    infer_instance

/-- 两个松预层的双积仍是松预层。 -/
lemma biprod (F G : TopCat.Presheaf AddCommGrpCat.{u} X) [F.IsFlasque] [G.IsFlasque] :
    (F ⊞ G).IsFlasque where
  epi {U V} i := by
    let evalU := (evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj U
    let evalV := (evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj V
    let : evalU.PreservesZeroMorphisms := evalU.preservesZeroMorphisms_of_additive
    let : evalV.PreservesZeroMorphisms := evalV.preservesZeroMorphisms_of_additive
    let : PreservesLimit (pair F G) evalU := by
      let : PreservesLimitsOfShape (Discrete WalkingPair) evalU := by infer_instance
      exact PreservesLimitsOfShape.preservesLimit
    let : PreservesLimit (pair F G) evalV := by
      let : PreservesLimitsOfShape (Discrete WalkingPair) evalV := by infer_instance
      exact PreservesLimitsOfShape.preservesLimit
    let : PreservesBinaryBiproduct F G evalU :=
      preservesBinaryBiproduct_of_preservesBinaryProduct _
    let : PreservesBinaryBiproduct F G evalV :=
      preservesBinaryBiproduct_of_preservesBinaryProduct _
    let eU := evalU.mapBiprod F G
    let eV := evalV.mapBiprod F G
    let pF : (F ⊞ G) ⟶ F := Limits.biprod.fst
    let pG : (F ⊞ G) ⟶ G := Limits.biprod.snd
    have hmap : (F ⊞ G).map i =
        eU.hom ≫ Limits.biprod.map (F.map i) (G.map i) ≫ eV.inv := by
      apply (cancel_mono eV.hom).1
      simp only [Category.assoc, eV.inv_hom_id]
      apply Limits.biprod.hom_ext
      · calc
          ((F ⊞ G).map i ≫ eV.hom) ≫ Limits.biprod.fst =
              (F ⊞ G).map i ≫ pF.app V := by
                dsimp [eV, pF]
                rw [Functor.mapBiprod_hom, Category.assoc, Limits.biprod.lift_fst]
                rfl
          _ = pF.app U ≫ F.map i := pF.naturality i
          _ = (eU.hom ≫ Limits.biprod.map (F.map i) (G.map i)) ≫
              Limits.biprod.fst := by
                dsimp [eU, pF]
                rw [Functor.mapBiprod_hom, Category.assoc, Limits.biprod.map_fst,
                  Limits.biprod.lift_fst_assoc]
                rfl
      · calc
          ((F ⊞ G).map i ≫ eV.hom) ≫ Limits.biprod.snd =
              (F ⊞ G).map i ≫ pG.app V := by
                dsimp [eV, pG]
                rw [Functor.mapBiprod_hom, Category.assoc, Limits.biprod.lift_snd]
                rfl
          _ = pG.app U ≫ G.map i := pG.naturality i
          _ = (eU.hom ≫ Limits.biprod.map (F.map i) (G.map i)) ≫
              Limits.biprod.snd := by
                dsimp [eU, pG]
                rw [Functor.mapBiprod_hom, Category.assoc, Limits.biprod.map_snd,
                  Limits.biprod.lift_snd_assoc]
                rfl
    rw [hmap]
    infer_instance

end IsFlasque
end Presheaf
end TopCat

section
namespace TopCat
open _root_.TopCat
namespace IsFlasque
open _root_.TopCat
open _root_.TopCat.Sheaf.IsFlasque

variable {X : TopCat.{u}}

/-- 层的松性在同构下不变。 -/
lemma of_iso {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (e : F ≅ G)
    [hG : G.IsFlasque] :
    F.IsFlasque := by
  let : TopCat.Presheaf.IsFlasque G.obj := hG
  exact _root_.OAI.AlgebraicTopology.Sheaf.FlasqueQuasiIso.TopCat.Presheaf.IsFlasque.of_iso (G := G.obj)
    ((TopCat.Sheaf.forget AddCommGrpCat.{u} X).mapIso e)

/-- 两个松层的双积仍是松层。 -/
lemma biprod (F G : TopCat.Sheaf AddCommGrpCat.{u} X)
    [hF : F.IsFlasque] [hG : G.IsFlasque] :
    (F ⊞ G).IsFlasque := by
  let : TopCat.Presheaf.IsFlasque (F.obj ⊞ G.obj) :=
    _root_.OAI.AlgebraicTopology.Sheaf.FlasqueQuasiIso.TopCat.Presheaf.IsFlasque.biprod F.obj G.obj
  let forget := TopCat.Sheaf.forget AddCommGrpCat.{u} X
  let : PreservesBinaryBiproduct F G forget :=
    preservesBinaryBiproduct_of_preservesBinaryProduct forget
  exact _root_.OAI.AlgebraicTopology.Sheaf.FlasqueQuasiIso.TopCat.Presheaf.IsFlasque.of_iso (G := F.obj ⊞ G.obj) (forget.mapBiprod F G)

namespace BoundedBelowComplex
open _root_.TopCat
open _root_.TopCat.Sheaf.IsFlasque

/-- 拟同构的映射锥是无环的。 -/
lemma mappingCone_acyclic_of_quasiIso
    {C : Type u} [Category C] [Abelian C]
    {K L : CochainComplex C ℤ} (f : K ⟶ L) [QuasiIso f] :
    (CochainComplex.mappingCone f).Acyclic := by
  rw [← HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic]
  apply ((HomotopyCategory.subcategoryAcyclic C).trW_iff_of_distinguished
    (CochainComplex.mappingCone.triangleh f)
    (HomotopyCategory.mappingCone_triangleh_distinguished f)).mp
  rw [← HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic]
  change HomotopyCategory.quasiIso C ℤᵘᵖ
    ((HomotopyCategory.quotient C ℤᵘᵖ).map f)
  rw [HomotopyCategory.quotient_map_mem_quasiIso_iff, HomologicalComplex.mem_quasiIso_iff]
  infer_instance

/-- 若一个态射的映射锥无环，则它是拟同构。 -/
lemma quasiIso_of_mappingCone_acyclic
    {C : Type u} [Category C] [Abelian C]
    {K L : CochainComplex C ℤ} (f : K ⟶ L)
    (h : (CochainComplex.mappingCone f).Acyclic) : QuasiIso f := by
  rw [← HomologicalComplex.mem_quasiIso_iff, ← HomotopyCategory.quotient_map_mem_quasiIso_iff,
    HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic]
  apply ((HomotopyCategory.subcategoryAcyclic C).trW_iff_of_distinguished
    (CochainComplex.mappingCone.triangleh f)
    (HomotopyCategory.mappingCone_triangleh_distinguished f)).mpr
  change (HomotopyCategory.subcategoryAcyclic C)
    ((HomotopyCategory.quotient C ℤᵘᵖ).obj
      (CochainComplex.mappingCone f))
  rw [HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic]
  exact h

/-- 无环性在上链复形的同构下不变。 -/
lemma acyclic_of_iso
    {C : Type u} [Category C] [Abelian C]
    {K L : CochainComplex C ℤ} (h : K.Acyclic) (e : K ≅ L) : L.Acyclic :=
  fun i => (h i).of_iso e

variable {K L : CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} X) ℤ}

/-- 若两个复形各项均为松层，则它们之间映射的映射锥的每一项也都是松层。 -/
lemma mappingCone_term_isFlasque (f : K ⟶ L)
    (hK : ∀ i, (K.X i).IsFlasque) (hL : ∀ i, (L.X i).IsFlasque) (i : ℤ) :
    ((CochainComplex.mappingCone f).X i).IsFlasque := by
  let : (K.X (i + 1) ⊞ L.X i).IsFlasque := _root_.OAI.AlgebraicTopology.Sheaf.FlasqueQuasiIso.TopCat.IsFlasque.biprod _ _
  exact _root_.OAI.AlgebraicTopology.Sheaf.FlasqueQuasiIso.TopCat.IsFlasque.of_iso (HomologicalComplex.homotopyCofiber.XIsoBiprod f i (i + 1) rfl)

/-- 各项均为松层的下有界复形之间的拟同构在取整体截面后
仍为拟同构。 -/
theorem globalSectionsComplex_map_quasiIso (f : K ⟶ L) [QuasiIso f]
    (nK nL : ℤ) [K.IsStrictlyGE nK] [L.IsStrictlyGE nL]
    (hK : ∀ i, (K.X i).IsFlasque) (hL : ∀ i, (L.X i).IsFlasque) :
    QuasiIso
      (((_root_.OAI.AlgebraicTopology.Sheaf.FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X).mapHomologicalComplex ℤᵘᵖ).map f) := by
  let M := CochainComplex.mappingCone f
  let n := min nK nL - 1
  let : M.IsStrictlyGE n := by
    dsimp [M, n]
    exact CochainComplex.isStrictlyGE_mappingCone f nK nL (min nK nL - 1)
      (by lia) (by lia)
  have hM : M.Acyclic := by
    dsimp [M]
    exact mappingCone_acyclic_of_quasiIso f
  have hMflasque : ∀ i, (M.X i).IsFlasque := by
    intro i
    dsimp [M]
    exact mappingCone_term_isFlasque f hK hL i
  have hglobal : (_root_.OAI.AlgebraicTopology.Sheaf.FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsComplex M).Acyclic :=
    _root_.OAI.AlgebraicTopology.Sheaf.FlasqueBoundedIs.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsComplex_acyclic M n hM hMflasque
  let F := _root_.OAI.AlgebraicTopology.Sheaf.FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
  have hcone :
      (CochainComplex.mappingCone
        ((F.mapHomologicalComplex ℤᵘᵖ).map f)).Acyclic :=
    acyclic_of_iso hglobal (CochainComplex.mappingCone.mapHomologicalComplexIso f F)
  exact quasiIso_of_mappingCone_acyclic _ hcone

end BoundedBelowComplex
end IsFlasque
end TopCat
end

end

end OAI.AlgebraicTopology.Sheaf.FlasqueQuasiIso
