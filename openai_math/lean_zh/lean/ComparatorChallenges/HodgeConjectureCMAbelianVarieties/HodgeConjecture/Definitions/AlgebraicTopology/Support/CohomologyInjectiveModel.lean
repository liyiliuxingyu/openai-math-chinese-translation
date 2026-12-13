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
import HodgeConjecture.Definitions.AlgebraicTopology.Support.Cohomology
import HodgeConjecture.Definitions.AlgebraicTopology.Support.DerivedSectionsLocalization
import HodgeConjecture.Definitions.AlgebraicTopology.Support.SectionRestrictionCone
import HodgeConjecture.Lemmas.AlgebraicTopology.Support.DerivedSectionsNaturality
import HodgeConjecture.Lemmas.AlgebraicTopology.Support.FlasqueSections
import HodgeConjecture.Mathlib.Algebra.Homology.DerivedCategory.KInjectiveHom
import HodgeConjecture.Mathlib.Algebra.Homology.HomComplexSingle
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic

import HodgeConjecture.Mathlib.Algebra.Homology.Notation

namespace OAI.AlgebraicTopology.Support.CohomologyInjectiveModel

open _root_.TopCat
open _root_.TopCat.Sheaf

/-!
# 用内射解消计算带支撑上同调

对于满足 `W = V ⊓ U ≤ V` 的开集，态射 `ℤ[V, W] → G` 对应于 `G` 在 `V` 上
且在 `W` 上为零的截面，即 `Γ_{X ∖ U}(V, G)`。对于 K-内射解消 `F → I`，
由此可将空间对的上同调 `H^n(V, W; F)` 与 `H^n(Γ_{X ∖ U}(V, I))` 等同。
-/

noncomputable section

open _root_.CategoryTheory Limits Abelian Opposite _root_.TopologicalSpace

namespace TopCat
open _root_.TopCat
namespace Sheaf
open _root_.TopCat
open _root_.TopCat.Sheaf

variable (X : TopCat.{0})

/-- 当 `W = V ⊓ U` 时，`Γ_{X ∖ U}(V, G) ≅ ker(G(V) → G(W))`。 -/
def supportedSectionsIsoKer (U V W : Opens X) (hW : V ⊓ U = W)
    (G : Sheaf AddCommGrpCat X) :
    ((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutside X U).obj G).obj.obj (op V) ≅
      AddCommGrpCat.of (G.obj.map (homOfLE (hW ▸ inf_le_left : W ≤ V)).op).hom.ker := by
  subst hW
  exact _root_.OAI.AlgebraicTopology.Support.DerivedSectionsOn.TopCat.Sheaf.sheafSectionsSupportedOutsideOnOpenIso X U V G ≪≫
    (kernelCompMono _ (_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.supportedOutsideIntersectionIso X U V G).hom).symm ≪≫
    kernelIsoOfEq (_root_.OAI.AlgebraicTopology.Support.FlasqueSections.TopCat.Sheaf.toOpenRestrictionPushforward_intersection X U V G) ≪≫
    AddCommGrpCat.kernelIsoKer _

lemma supportedSectionsIsoKer_hom_subtype (U V W : Opens X) (hW : V ⊓ U = W)
    (G : Sheaf AddCommGrpCat X) :
    (supportedSectionsIsoKer X U V W hW G).hom ≫ AddCommGrpCat.ofHom (AddSubgroup.subtype _) =
      ((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutsideInclusion X U).app G).hom.app (op V) := by
  subst hW
  simp [supportedSectionsIsoKer, kernelCompMono]


/-- 若 `U' ≤ U` 且 `V' ≤ V`，则映射 `Γ_{X ∖ U}(V, K) → Γ_{X ∖ U'}(V', K)` 先扩大支撑，
再限制截面。 -/
def supportedSectionsRestriction {U U' V V' : Opens X} (hU : U' ≤ U) (hV : V' ≤ V)
    (K : CochainComplex (Sheaf AddCommGrpCat X) ℤ) :
    ((_root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation X V).mapHomologicalComplex ℤᵘᵖ).obj
        (((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutside X U).mapHomologicalComplex ℤᵘᵖ).obj K) ⟶
      ((_root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation X V').mapHomologicalComplex ℤᵘᵖ).obj
        (((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutside X U').mapHomologicalComplex ℤᵘᵖ).obj K) :=
  ((_root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation X V).mapHomologicalComplex ℤᵘᵖ).map
      (((_root_.OAI.AlgebraicTopology.Support.DerivedSectionsNaturality.TopCat.Sheaf.sheafSectionsSupportedOutsideMap X hU).mapHomologicalComplex ℤᵘᵖ).app K) ≫
    _root_.OAI.AlgebraicTopology.Support.SectionRestrictionCone.TopCat.Sheaf.sectionComplexRestriction X ℤᵘᵖ _ (homOfLE hV)

set_option linter.auxLemma false
attribute [local implicit_reducible] TopCat.Sheaf TopCat.instCategorySheaf._aux_1
  TopCat.instCategorySheaf._aux_3 TopCat.instCategorySheaf._aux_5

variable (U V W : Opens X) (hW : V ⊓ U = W)

/-- 当 `W = V ⊓ U` 时，将空间对所对应的层 `ℤ[V, W]` 视为景范畴中的对象。 -/
abbrev pairSheaf' : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat :=
  _root_.OAI.CategoryTheory.Sites.SheafCohomologyPair.Sheaf.pairSheaf (homOfLE (hW ▸ inf_le_left : W ≤ V))

/-- 在生成元处对态射 `ℤ[V, W] ⟶ G` 求值，得到 `G` 在 `V` 上的截面。 -/
def pairSheafHomEvaluation (G : Sheaf AddCommGrpCat X) :
    (preadditiveCoyoneda.obj (op (pairSheaf' X U V W hW))).obj G ⟶ G.obj.obj (op V) :=
  AddCommGrpCat.ofHom
    ((_root_.OAI.CategoryTheory.Sites.SheafCohomologyPair.Sheaf.freeAbelianSheafHomAddEquiv V G).toAddMonoidHom.comp
      (preadditiveCoyoneda.map (cokernel.π _).op |>.app G).hom)

lemma pairSheafHomEvaluation_naturality {G G' : Sheaf AddCommGrpCat X} (g : G ⟶ G') :
    pairSheafHomEvaluation X U V W hW G ≫ g.hom.app (op V) =
      (preadditiveCoyoneda.obj (op (pairSheaf' X U V W hW))).map g ≫
        pairSheafHomEvaluation X U V W hW G' := rfl

/-- `Hom(ℤ[V, W], G) ≅ Γ_{X ∖ U}(V, G)`. -/
def pairSheafHomIsoSupportedSections (G : Sheaf AddCommGrpCat X) :
    (preadditiveCoyoneda.obj (op (pairSheaf' X U V W hW))).obj G ≅
      ((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutside X U).obj G).obj.obj (op V) :=
  (_root_.OAI.CategoryTheory.Sites.SheafCohomologyPair.Sheaf.pairSheafHomAddEquiv _ G).toAddCommGrpIso ≪≫
    (supportedSectionsIsoKer X U V W hW G).symm

lemma pairSheafHomIsoSupportedSections_hom_inclusion (G : Sheaf AddCommGrpCat X) :
    (pairSheafHomIsoSupportedSections X U V W hW G).hom ≫
      ((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutsideInclusion X U).app G).hom.app (op V) =
      pairSheafHomEvaluation X U V W hW G := by
  rw [← supportedSectionsIsoKer_hom_subtype X U V W hW G, pairSheafHomIsoSupportedSections,
    Iso.trans_hom,
    Category.assoc, Iso.symm_hom, Iso.inv_hom_id_assoc]
  rfl

instance (G : Sheaf AddCommGrpCat X) :
    Mono (((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutsideInclusion X U).app G).hom.app (op V)) := by
  rw [← _root_.OAI.AlgebraicTopology.Support.DerivedSectionsOn.TopCat.Sheaf.sheafSectionsSupportedOutsideOnOpenIso_hom_ι]
  infer_instance

lemma pairSheafHomIsoSupportedSections_naturality {G G' : Sheaf AddCommGrpCat X} (g : G ⟶ G') :
    (pairSheafHomIsoSupportedSections X U V W hW G).hom ≫
        ((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutside X U).map g).hom.app (op V) =
      (preadditiveCoyoneda.obj (op (pairSheaf' X U V W hW))).map g ≫
        (pairSheafHomIsoSupportedSections X U V W hW G').hom := by
  apply (cancel_mono (((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutsideInclusion X U).app G').hom.app (op V))).1
  rw [Category.assoc, Category.assoc, pairSheafHomIsoSupportedSections_hom_inclusion,
    ← pairSheafHomEvaluation_naturality, ← pairSheafHomIsoSupportedSections_hom_inclusion,
    Category.assoc]
  congr 1
  exact (congrArg (fun h => h.hom.app (op V))
    ((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutsideInclusion X U).naturality g))

/-- 对于层复形 `K`，有 `Hom^•(ℤ[V, W][0], K) ≅ Γ_{X ∖ U}(V, K)`。 -/
def homComplexPairSheafIsoSupportedSections
    (K : CochainComplex (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat) ℤ) :
    CochainComplex.HomComplex
        ((CochainComplex.singleFunctor _ 0).obj (pairSheaf' X U V W hW)) K ≅
      ((_root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation X V).mapHomologicalComplex ℤᵘᵖ).obj
        (((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutside X U).mapHomologicalComplex ℤᵘᵖ).obj K) :=
  _root_.OAI.Algebra.Homology.HomComplexSingle.CochainComplex.HomComplex.fromSingleZeroIsoPreadditiveCoyoneda _ K ≪≫
    HomologicalComplex.Hom.isoOfComponents
      (fun n => pairSheafHomIsoSupportedSections X U V W hW (K.X n))
      (fun i j _ => pairSheafHomIsoSupportedSections_naturality X U V W hW (K.d i j))

variable [HasExt.{1} (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat)]

local instance instHasDerivedCategorySheafOpensCarrierGrothendieckTopologyAddCommGrpCat_oAI :
    HasDerivedCategory (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat) :=
  HasDerivedCategory.standard _

/-- 对于 `F` 的 K-内射解消 `F[0] → I`，有 `H^n(V, W; F) ≃ H^n(Γ_{X ∖ U}(V, I))`。 -/
def relHAddEquivSupportedSectionsHomology (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat)
    (I : CochainComplex (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat) ℤ) [I.IsKInjective]
    (ι : (CochainComplex.singleFunctor _ 0).obj F ⟶ I) [QuasiIso ι] (n : ℕ) :
    _root_.OAI.CategoryTheory.Sites.SheafCohomologyPair.Sheaf.relH F n (homOfLE (hW ▸ inf_le_left : W ≤ V)) ≃+
      (((_root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation X V).mapHomologicalComplex ℤᵘᵖ).obj
        (((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutside X U).mapHomologicalComplex ℤᵘᵖ).obj
          I)).homology n :=
  haveI : IsIso (DerivedCategory.Q.map ι) := (DerivedCategory.isIso_Q_map_iff_quasiIso (φ := ι)).2
    inferInstance
  Ext.homAddEquiv.trans <|
    (show ShiftedHom (DerivedCategory.Q.obj
        ((CochainComplex.singleFunctor _ 0).obj (pairSheaf' X U V W hW)))
        (DerivedCategory.Q.obj ((CochainComplex.singleFunctor _ 0).obj F)) (n : ℤ) ≃+
      ShiftedHom (DerivedCategory.Q.obj
        ((CochainComplex.singleFunctor _ 0).obj (pairSheaf' X U V W hW)))
        (DerivedCategory.Q.obj I) (n : ℤ) from
      _root_.OAI.Algebra.Homology.DerivedCategoryInjectiveHom.CategoryTheory.isoHomCongrAddEquiv (Iso.refl _)
        ((shiftFunctor _ (n : ℤ)).mapIso (asIso (DerivedCategory.Q.map ι)))).trans <|
    (_root_.OAI.Algebra.Homology.DerivedCategoryInjectiveHom.CochainComplex.kInjectiveDerivedHomAddEquivCohomologyClass _ I n).trans <|
    (CochainComplex.HomComplex.homologyAddEquiv _ I n).symm.trans
      (HomologicalComplex.homologyMapIso
        (homComplexPairSheafIsoSupportedSections X U V W hW I) n).addCommGroupIsoToAddEquiv

end Sheaf
end TopCat

end

end OAI.AlgebraicTopology.Support.CohomologyInjectiveModel
