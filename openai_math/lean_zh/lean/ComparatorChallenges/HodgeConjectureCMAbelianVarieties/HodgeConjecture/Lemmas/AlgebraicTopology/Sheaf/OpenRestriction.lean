/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import HodgeConjecture.Mathlib.Algebra.Homology.Notation

import HodgeConjecture.Lemmas.AlgebraicTopology.Support.DerivedSectionsLocalization
import HodgeConjecture.Lemmas.AlgebraicTopology.Support.SheafCohomology
import Mathlib.CategoryTheory.Sites.GlobalSections

import HodgeConjecture.Mathlib.CategoryTheory.ConcreteCategory.Notation

namespace OAI.AlgebraicTopology.Sheaf.OpenRestriction

open _root_.TopCat
open _root_.TopCat.Sheaf

/-!
# 到开集的正合限制及其伴随

通常的开集限制既是景之间连续函子的直像（因而
左正合），又同构于拓扑逆像（因而右正合）。
这里给出它与开嵌入直像的伴随关系，并写出用于定义
带支撑截面的限制单位态射。
-/

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.TopologicalSpace Opposite

universe u

section
namespace TopCat
open _root_.TopCat

variable (X : TopCat.{u}) (U : Opens X)

set_option backward.isDefEq.respectTransparency false in
instance openSheafRestriction_preservesFiniteLimits :
    PreservesFiniteLimits (U.isOpenEmbedding.sheafPullback AddCommGrpCat.{u}) := by
  constructor
  intro J _ _
  let R := U.isOpenEmbedding.sheafPullback AddCommGrpCat.{u}
  let T := sheafToPresheaf (Opens.grothendieckTopology (TopCat.of U)) AddCommGrpCat.{u}
  let : PreservesLimitsOfShape J (R ⋙ T) :=
    inferInstanceAs (PreservesLimitsOfShape J
      (sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} ⋙
        (Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj U.isOpenEmbedding.functor.op))
  let : T.Full := inferInstanceAs
    (sheafToPresheaf (Opens.grothendieckTopology (TopCat.of U)) AddCommGrpCat.{u}).Full
  let : T.Faithful := inferInstanceAs
    (sheafToPresheaf (Opens.grothendieckTopology (TopCat.of U)) AddCommGrpCat.{u}).Faithful
  exact preservesLimitsOfShape_of_reflects_of_preserves R T

set_option backward.isDefEq.respectTransparency false in
instance openSheafRestriction_preservesFiniteColimits :
    PreservesFiniteColimits (U.isOpenEmbedding.sheafPullback AddCommGrpCat.{u}) :=
  preservesFiniteColimits_of_natIso (U.isOpenEmbedding.sheafPullbackIso AddCommGrpCat.{u})

instance openSheafRestriction_additive :
    (U.isOpenEmbedding.sheafPullback AddCommGrpCat.{u}).Additive where
  map_add := by intros; rfl

instance openSheafRestriction_isFlasque (F : Sheaf AddCommGrpCat.{u} X) [F.IsFlasque] :
    ((U.isOpenEmbedding.sheafPullback AddCommGrpCat.{u}).obj F).IsFlasque where
  epi i := by
    change Epi (F.obj.map _)
    infer_instance

/-- 到开集的限制保持系数复形之间的拟同构。 -/
lemma openSheafRestriction_map_quasiIso
    {K L : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℤ}
    (f : K ⟶ L) [QuasiIso f] :
    QuasiIso (((U.isOpenEmbedding.sheafPullback AddCommGrpCat.{u}).mapHomologicalComplex
      ℤᵘᵖ).map f) := inferInstance

/-- 设 `j : U → X` 是拓扑空间中开子集的包含映射。给定阿贝尔群层 `F`，
它定义在 `U` 上。自然映射 `(j_*F)|_U → F` 将 `U` 的开子集上的截面
与其在 `X` 中的像上的截面等同。这是限制函子与直像函子之间伴随的余单位。 -/
def openSheafRestrictionCounit :
    pushforward AddCommGrpCat.{u} U.inclusion' ⋙
      U.isOpenEmbedding.sheafPullback AddCommGrpCat.{u} ⟶
        𝟭 (Sheaf AddCommGrpCat.{u} (TopCat.of U)) where
  app F := ⟨{
    app V := F.obj.map (U.isOpenEmbedding.isOpenMap.adjunction.unit.app V.unop).op
    naturality V W f := by
      change F.obj.map _ ≫ F.obj.map _ = F.obj.map _ ≫ F.obj.map f
      rw [← F.obj.map_comp, ← F.obj.map_comp]
      congr 1 }⟩
  naturality F G f := by
    apply CategoryTheory.Sheaf.hom_ext_iff.mpr
    ext V : 2
    exact (f.hom.naturality _).symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- 设 `j : U → X` 是拓扑空间中开子集的包含映射。阿贝尔群层到
`U` 的限制函子是沿 `j` 的直像函子的左伴随。该伴随
将态射 `F|_U → G` 与态射 `F → j_*G` 对应，其单位将 `F` 的截面映到
它们在 `U` 上的限制。 -/
def openSheafRestrictionAdjunction :
    U.isOpenEmbedding.sheafPullback AddCommGrpCat.{u} ⊣
      pushforward AddCommGrpCat.{u} U.inclusion' :=
  Adjunction.mkOfUnitCounit
    { unit := _root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.toOpenRestrictionPushforward X U
      counit := openSheafRestrictionCounit X U
      left_triangle := by
        ext F : 2
        apply CategoryTheory.Sheaf.hom_ext_iff.mpr
        ext V : 2
        change F.obj.map _ ≫ F.obj.map _ = 𝟙 _
        rw [← F.obj.map_comp]
        convert F.obj.map_id _ using 1
      right_triangle := by
        ext F : 2
        apply CategoryTheory.Sheaf.hom_ext_iff.mpr
        ext V : 2
        change F.obj.map _ ≫ F.obj.map _ = 𝟙 _
        rw [← F.obj.map_comp]
        convert F.obj.map_id _ using 1 }

/-- 通过层化的单位态射本身，开子空间上的常值截面被映到环境空间上
常值层的限制中。 -/
def constantToOpenSheafRestriction (A : AddCommGrpCat.{u}) :
    𝓒[↧U; A] ⟶
      (U.isOpenEmbedding.sheafPullback AddCommGrpCat).obj 𝓒[X; A] :=
  ⟨sheafifyLift (Opens.grothendieckTopology (TopCat.of U))
    (Functor.whiskerLeft U.isOpenEmbedding.functor.op
      (toSheafify (Opens.grothendieckTopology X) 𝓒ᵖ[X; A]))
    ((U.isOpenEmbedding.sheafPullback AddCommGrpCat).obj
      𝓒[X; A]).property⟩

@[reassoc]
lemma toSheafify_constantToOpenSheafRestriction (A : AddCommGrpCat.{u}) :
    toSheafify (Opens.grothendieckTopology (TopCat.of U)) 𝓒ᵖ[↧U; A] ≫
      (constantToOpenSheafRestriction X U A).hom =
    Functor.whiskerLeft U.isOpenEmbedding.functor.op
      (toSheafify (Opens.grothendieckTopology X) 𝓒ᵖ[X; A]) :=
  toSheafify_sheafifyLift _ _ _

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- 先限制环境空间上的常值截面，再应用常值层与开集限制的
比较映射，所得即为定义支撑所用的限制单位态射。 -/
@[reassoc]
lemma constantRestriction_pushforward_constantToOpen (A : AddCommGrpCat.{u}) :
    _root_.OAI.AlgebraicTopology.Support.SheafCohomology.TopCat.Sheaf.constantRestriction U.inclusion' A ≫
      (pushforward AddCommGrpCat U.inclusion').map
        (constantToOpenSheafRestriction X U A) =
    (_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.toOpenRestrictionPushforward X U).app
      𝓒[X; A] := by
  apply CategoryTheory.Sheaf.hom_ext_iff.mpr
  apply sheafify_hom_ext
  · exact ((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.openRestrictionPushforward X U).obj 𝓒[X; A]).property
  rw [ObjectProperty.FullSubcategory.comp_hom, ← Category.assoc,
    _root_.OAI.AlgebraicTopology.Support.SheafCohomology.TopCat.Sheaf.toSheafify_constantRestriction]
  ext V : 2
  change (toSheafify (Opens.grothendieckTopology (TopCat.of U)) 𝓒ᵖ[↧U; A]).app _ ≫
      (constantToOpenSheafRestriction X U A).hom.app _ = _
  rw [← NatTrans.comp_app, toSheafify_constantToOpenSheafRestriction]
  simpa [_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.toOpenRestrictionPushforward, Topology.IsOpenEmbedding.sheafPullback,
    Functor.sheafPushforwardContinuous, constantSheaf, _root_.OAI.AlgebraicTopology.Sheaf.Constant.TopCat.const,
    _root_.OAI.AlgebraicTopology.Sheaf.Constant.TopCat.constantFunctor] using
    ((toSheafify (Opens.grothendieckTopology X) 𝓒ᵖ[X; A]).naturality
        (U.isOpenEmbedding.isOpenMap.adjunction.counit.app V.unop).op)

/-- 设 `U` 是拓扑空间 `X` 中的开集，`A` 是阿贝尔群。这个从
常值层 `A_X` 的限制到常值层 `A_U` 的映射，与 `A_X →
j_*A_U` 伴随对应，其中 `j : U → X` 为包含映射。它保持常值截面。 -/
def openSheafRestrictionToConstant (A : AddCommGrpCat.{u}) :
    (U.isOpenEmbedding.sheafPullback AddCommGrpCat).obj
        𝓒[X; A] ⟶ 𝓒[↧U; A] :=
  ((openSheafRestrictionAdjunction X U).homEquiv _ _).symm
    (_root_.OAI.AlgebraicTopology.Support.SheafCohomology.TopCat.Sheaf.constantRestriction U.inclusion' A)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
lemma openSheafRestrictionToConstant_constantToOpen (A : AddCommGrpCat.{u}) :
    openSheafRestrictionToConstant X U A ≫ constantToOpenSheafRestriction X U A = 𝟙 _ := by
  apply ((openSheafRestrictionAdjunction X U).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right, openSheafRestrictionToConstant,
    Equiv.apply_symm_apply, Adjunction.homEquiv_id]
  exact constantRestriction_pushforward_constantToOpen X U A

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
lemma constantToOpen_openSheafRestrictionToConstant (A : AddCommGrpCat.{u}) :
    constantToOpenSheafRestriction X U A ≫ openSheafRestrictionToConstant X U A = 𝟙 _ := by
  apply CategoryTheory.Sheaf.hom_ext_iff.mpr
  apply sheafify_hom_ext
  · exact 𝓒[↧U; A].property
  rw [ObjectProperty.FullSubcategory.comp_hom, ← Category.assoc,
    toSheafify_constantToOpenSheafRestriction]
  ext V : 2
  change _ ≫ (((U.isOpenEmbedding.sheafPullback AddCommGrpCat).map
    (_root_.OAI.AlgebraicTopology.Support.SheafCohomology.TopCat.Sheaf.constantRestriction U.inclusion' A)).hom.app V ≫
      ((openSheafRestrictionCounit X U).app _).hom.app V) = _
  change (toSheafify (Opens.grothendieckTopology X) 𝓒ᵖ[X; A] ≫
    (_root_.OAI.AlgebraicTopology.Support.SheafCohomology.TopCat.Sheaf.constantRestriction U.inclusion' A).hom).app _ ≫ _ = _
  rw [_root_.OAI.AlgebraicTopology.Support.SheafCohomology.TopCat.Sheaf.toSheafify_constantRestriction]
  exact ((toSheafify (Opens.grothendieckTopology (TopCat.of U)) 𝓒ᵖ[↧U; A]).naturality
      (U.isOpenEmbedding.isOpenMap.adjunction.unit.app V.unop).op).symm

/-- 通过由常值截面诱导且显式归一化的映射，
取常值层与限制到开集可交换。 -/
def constantOpenSheafRestrictionIso (A : AddCommGrpCat.{u}) :
    𝓒[↧U; A] ≅
      (U.isOpenEmbedding.sheafPullback AddCommGrpCat).obj 𝓒[X; A] where
  hom := constantToOpenSheafRestriction X U A
  inv := openSheafRestrictionToConstant X U A
  hom_inv_id := constantToOpen_openSheafRestrictionToConstant X U A
  inv_hom_id := openSheafRestrictionToConstant_constantToOpen X U A

end TopCat
end

end

end OAI.AlgebraicTopology.Sheaf.OpenRestriction
