/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import HodgeConjecture.Lemmas.AlgebraicTopology.Support.DerivedSectionsNaturality
import Mathlib.Topology.Sheaves.Flasque
import Mathlib.Topology.Sheaves.SheafCondition.PairwiseIntersections

namespace OAI.AlgebraicTopology.Support.FlasqueSections

open _root_.TopCat
open _root_.TopCat.Sheaf

/-!
# 取带支撑截面保持松层性质

`V` 上的带支撑截面可与被排除的开集 `U` 上的零截面粘合，得到
`V ⊔ U` 上的截面。当 `V ≤ W` 时，利用松层性质可将其延拓到 `W ⊔ U`。
该延拓在 `W` 上的限制于 `W ⊓ U` 上为零，因而属于定义带支撑截面的核。
-/

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.TopologicalSpace Opposite

universe u

namespace TopCat
open _root_.TopCat
namespace Sheaf
open _root_.TopCat
open _root_.TopCat.Sheaf

variable (X : TopCat.{u}) (U V : Opens X) (F : Sheaf AddCommGrpCat.{u} X)

/-- 上述等同保持限制态射。 -/
@[reassoc]
theorem toOpenRestrictionPushforward_intersection :
    (((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.toOpenRestrictionPushforward X U).app F).hom.app (op V)) ≫
      (_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.supportedOutsideIntersectionIso X U V F).hom =
        F.obj.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op := by
  change F.obj.map _ ≫ F.obj.map _ = F.obj.map _
  rw [← F.obj.map_comp]
  congr 1

/-- 带支撑截面的包含映射限制到交集后为零。 -/
@[reassoc]
theorem supportedOutsideInclusion_restrict_intersection :
    ((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutsideInclusion X U).app F).hom.app (op V) ≫
      F.obj.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op = 0 := by
  rw [← toOpenRestrictionPushforward_intersection X U V F, ← Category.assoc]
  have h := congrArg (fun f => f.hom.app (op V))
    (_root_.OAI.AlgebraicTopology.Support.DerivedSectionsOn.TopCat.Sheaf.sheafSectionsSupportedOutsideInclusion_restriction X U F)
  change ((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutsideInclusion X U).app F).hom.app (op V) ≫
    ((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.toOpenRestrictionPushforward X U).app F).hom.app (op V) = 0 at h
  rw [h, zero_comp]

/-- 借助开集上核之间的典范比较，可将在交集上为零的截面提升到
定义带支撑截面的核中。 -/
theorem exists_supportedOutsideSection_of_restrict_eq_zero
    (s : F.presheaf.obj (op V))
    (hs : F.obj.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op s = 0) :
    ∃ t : ((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutside X U).obj F).presheaf.obj (op V),
      ((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutsideInclusion X U).app F).hom.app (op V) t = s := by
  let r := ((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.toOpenRestrictionPushforward X U).app F).hom.app (op V)
  have hr : r s = 0 := by
    apply (ConcreteCategory.bijective_of_isIso (_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.supportedOutsideIntersectionIso X U V F).hom).1
    rw [map_zero]
    exact (ConcreteCategory.congr_hom
      (toOpenRestrictionPushforward_intersection X U V F) s).trans hs
  let e := _root_.OAI.AlgebraicTopology.Support.DerivedSectionsOn.TopCat.Sheaf.sheafSectionsSupportedOutsideOnOpenIso X U V F ≪≫ AddCommGrpCat.kernelIsoKer r
  let a : r.hom.ker := ⟨s, hr⟩
  refine ⟨e.inv a, ?_⟩
  have he : e.hom ≫ AddCommGrpCat.ofHom r.hom.ker.subtype =
      ((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutsideInclusion X U).app F).hom.app (op V) := by
    simp only [e, Iso.trans_hom, Category.assoc,
      AddCommGrpCat.kernelIsoKer_hom_comp_subtype]
    exact _root_.OAI.AlgebraicTopology.Support.DerivedSectionsOn.TopCat.Sheaf.sheafSectionsSupportedOutsideOnOpenIso_hom_ι X U V F
  rw [← he]
  change (AddCommGrpCat.ofHom r.hom.ker.subtype) (e.hom (e.inv a)) = s
  have hai : e.hom (e.inv a) = a := ConcreteCategory.congr_hom e.inv_hom_id a
  rw [hai]
  rfl

/-- 设 `X` 为拓扑空间，`U,V` 为开集，`F` 为阿贝尔群层。`F` 在
`V` 上且在 `V ∩ U` 上为零的截面可与 `U` 上的零截面唯一地粘合。
此加法映射将该截面送至粘合所得的 `V ∪ U` 上的截面。 -/
def supportedOutsideGlueZero :
    ((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutside X U).obj F).obj.obj (op V) ⟶ F.obj.obj (op (V ⊔ U)) :=
  F.interUnionPullbackConeLift V U
    (PullbackCone.mk
      (((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutsideInclusion X U).app F).hom.app (op V))
      (0 : ((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutside X U).obj F).obj.obj (op V) ⟶ F.obj.obj (op U))
      (by rw [supportedOutsideInclusion_restrict_intersection, zero_comp]))

/-- 与零截面粘合后，在原开集上仍得到给定截面。 -/
@[reassoc (attr := simp)]
theorem supportedOutsideGlueZero_restrict_left :
    supportedOutsideGlueZero X U V F ≫
      F.obj.map (homOfLE (le_sup_left : V ≤ V ⊔ U)).op =
        ((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutsideInclusion X U).app F).hom.app (op V) :=
  F.interUnionPullbackConeLift_left V U _

/-- 同一粘合截面在被排除的开集上恰为零。 -/
@[reassoc (attr := simp)]
theorem supportedOutsideGlueZero_restrict_right :
    supportedOutsideGlueZero X U V F ≫
      F.obj.map (homOfLE (le_sup_right : U ≤ V ⊔ U)).op = 0 :=
  F.interUnionPullbackConeLift_right V U _

variable {V} {W : Opens X}

/-- 若原层是松层，则每个带支撑截面均可沿开集的包含映射延拓。
具体做法是先与零截面粘合，再作延拓。 -/
theorem sheafSectionsSupportedOutside_restriction_surjective [F.IsFlasque]
    (hVW : V ≤ W) :
    Function.Surjective (((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutside X U).obj F).obj.map
      (homOfLE hVW).op) := by
  intro a
  let G := (_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutside X U).obj F
  let ι := (_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutsideInclusion X U).app F
  have hsup : V ⊔ U ≤ W ⊔ U := sup_le_sup_right hVW U
  obtain ⟨t, ht⟩ := (AddCommGrpCat.epi_iff_surjective
    (F.obj.map (homOfLE hsup).op)).mp inferInstance
      (supportedOutsideGlueZero X U V F a)
  have htU : F.obj.map (homOfLE (le_sup_right : U ≤ W ⊔ U)).op t = 0 := by
    calc
      _ = F.obj.map (homOfLE (le_sup_right : U ≤ V ⊔ U)).op
          (F.obj.map (homOfLE hsup).op t) := by
        rw [← Functor.map_comp_apply]
        rfl
      _ = F.obj.map (homOfLE (le_sup_right : U ≤ V ⊔ U)).op
          (supportedOutsideGlueZero X U V F a) := by rw [ht]
      _ = 0 := ConcreteCategory.congr_hom (supportedOutsideGlueZero_restrict_right X U V F) a
  let b := F.obj.map (homOfLE (le_sup_left : W ≤ W ⊔ U)).op t
  have hb : F.obj.map (homOfLE (inf_le_left : W ⊓ U ≤ W)).op b = 0 := by
    calc
      _ = F.obj.map (homOfLE (inf_le_right : W ⊓ U ≤ U)).op
          (F.obj.map (homOfLE (le_sup_right : U ≤ W ⊔ U)).op t) := by
        dsimp [b]
        rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
        rfl
      _ = 0 := by rw [htU, map_zero]
  obtain ⟨c, hc⟩ := exists_supportedOutsideSection_of_restrict_eq_zero X U W F b hb
  have hι : Function.Injective (ι.hom.app (op V)) := by
    apply (AddCommGrpCat.mono_iff_injective _).mp
    change Mono (((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutsideInclusion X U).app F).hom.app (op V))
    rw [← _root_.OAI.AlgebraicTopology.Support.DerivedSectionsOn.TopCat.Sheaf.sheafSectionsSupportedOutsideOnOpenIso_hom_ι X U V F]
    infer_instance
  refine ⟨c, hι ?_⟩
  calc
    ι.hom.app (op V) (G.obj.map (homOfLE hVW).op c) =
        F.obj.map (homOfLE hVW).op (ι.hom.app (op W) c) :=
      ConcreteCategory.congr_hom (ι.hom.naturality (homOfLE hVW).op) c
    _ = F.obj.map (homOfLE hVW).op b := by rw [hc]
    _ = F.obj.map (homOfLE (le_sup_left : V ≤ V ⊔ U)).op
        (F.obj.map (homOfLE hsup).op t) := by
      dsimp [b]
      rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
      rfl
    _ = F.obj.map (homOfLE (le_sup_left : V ≤ V ⊔ U)).op
        (supportedOutsideGlueZero X U V F a) := by rw [ht]
    _ = ι.hom.app (op V) a :=
      ConcreteCategory.congr_hom (supportedOutsideGlueZero_restrict_left X U V F) a

/-- 层值带支撑截面函子保持松层。 -/
instance sheafSectionsSupportedOutside_isFlasque [F.IsFlasque] :
    ((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutside X U).obj F).IsFlasque where
  epi {V W} i := by
    exact (AddCommGrpCat.epi_iff_surjective _).mpr
      (sheafSectionsSupportedOutside_restriction_surjective X U F (leOfHom i.unop))

/-- 等价地，对任意闭子集，取支撑于该闭子集的截面保持松层性质。 -/
instance sheafSectionsWithClosedSupport_isFlasque (Z : Closeds X) [F.IsFlasque] :
    ((_root_.OAI.AlgebraicTopology.Support.DerivedSectionsOn.TopCat.Sheaf.sheafSectionsWithClosedSupport X Z).obj F).IsFlasque :=
  sheafSectionsSupportedOutside_isFlasque X Z.compl F

end Sheaf
end TopCat

end

end OAI.AlgebraicTopology.Support.FlasqueSections
