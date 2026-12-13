/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import HodgeConjecture.Definitions.AlgebraicTopology.Sheaf.OpenInjectiveResolution
import HodgeConjecture.Lemmas.AlgebraicTopology.Sheaf.FlasqueExtendNat

import HodgeConjecture.Mathlib.CategoryTheory.ConcreteCategory.Notation

namespace OAI.AlgebraicTopology.Sheaf.OpenInjectiveTo

open _root_.CochainComplex
open _root_.TopCat
open _root_.TopCat.Sheaf

/-!
# 比较环境空间上的解消与开子空间上的解消

以下引理涉及此模块中的定义，见
`HodgeConjecture.Definitions.AlgebraicTopology.Sheaf.OpenInjectiveResolution`。
-/

/-! ### 仅用于证明的构造 -/

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.TopologicalSpace Opposite

section
namespace TopCat
open _root_.TopCat

variable (X : TopCat.{0}) (U : Opens X) (A : AddCommGrpCat.{0})

/-- 设 `U` 是拓扑空间 `X` 中的开集，`A` 是阿贝尔群。给定所选的
内射解消 `I`，它解消常值层 `A_X`。这里给出的非负次上链复形
`I|_U` 由将各层和微分限制到 `U` 得到。 -/
def restrictedAmbientConstantResolution :
    CochainComplex (Sheaf AddCommGrpCat.{0} (TopCat.of U)) ℕ :=
  ((U.isOpenEmbedding.sheafPullback AddCommGrpCat).mapHomologicalComplex (.up ℕ)).obj
    (_root_.OAI.AlgebraicTopology.Sheaf.OpenInjectiveResolution.TopCat.ambientConstantInjectiveResolution X A).cocomplex

/-- 设 `U` 是拓扑空间 `X` 中的开集，`A` 是阿贝尔群。给定所选的
内射解消 `I`，它解消常值层 `A_X`。这里的增广映射 `A_U[0] → I|_U`
由限制 `I` 的增广映射并将 `A_X|_U` 与 `A_U` 等同而得。 -/
def restrictedAmbientConstantAugmentation :
    (CochainComplex.single₀ (Sheaf AddCommGrpCat.{0} (TopCat.of U))).obj
        𝓒[↧U; A] ⟶
      restrictedAmbientConstantResolution X U A :=
  (CochainComplex.single₀ _).map (_root_.OAI.AlgebraicTopology.Sheaf.OpenRestriction.TopCat.constantOpenSheafRestrictionIso X U A).hom ≫
    (HomologicalComplex.singleMapHomologicalComplex
      (U.isOpenEmbedding.sheafPullback AddCommGrpCat) (.up ℕ) 0).inv.app _ ≫
    ((U.isOpenEmbedding.sheafPullback AddCommGrpCat).mapHomologicalComplex (.up ℕ)).map
      (_root_.OAI.AlgebraicTopology.Sheaf.OpenInjectiveResolution.TopCat.ambientConstantInjectiveResolution X A).ι

set_option backward.isDefEq.respectTransparency false in
instance restrictedAmbientConstantAugmentation_mono :
    Mono (restrictedAmbientConstantAugmentation X U A) := by
  let : Mono (_root_.OAI.AlgebraicTopology.Sheaf.OpenInjectiveResolution.TopCat.ambientConstantInjectiveResolution X A).ι :=
    HomologicalComplex.mono_of_mono_f _ (fun _ => inferInstance)
  dsimp only [restrictedAmbientConstantAugmentation]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
instance restrictedAmbientConstantAugmentation_quasiIso :
    QuasiIso (restrictedAmbientConstantAugmentation X U A) := by
  let : QuasiIso (_root_.OAI.AlgebraicTopology.Sheaf.OpenInjectiveResolution.TopCat.ambientConstantInjectiveResolution X A).ι :=
    (_root_.OAI.AlgebraicTopology.Sheaf.OpenInjectiveResolution.TopCat.ambientConstantInjectiveResolution X A).quasiIso
  have : QuasiIso
      (((U.isOpenEmbedding.sheafPullback AddCommGrpCat).mapHomologicalComplex (.up ℕ)).map
        (_root_.OAI.AlgebraicTopology.Sheaf.OpenInjectiveResolution.TopCat.ambientConstantInjectiveResolution X A).ι) :=
    HomologicalComplex.quasiIso_map_of_preservesHomology _ _
  dsimp only [restrictedAmbientConstantAugmentation]
  infer_instance

/-- 设 `U` 是拓扑空间 `X` 中的开集，`A` 是阿贝尔群。给定所选的
内射解消 `I,J`，它们分别解消常值层 `A_X,A_U`。这个上链映射 `I|_U → J`
延拓 `A_U` 的恒等映射，即将限制后的增广映射与它复合，恰得
`J` 的增广映射。 -/
def restrictedAmbientToOpenResolution :
    restrictedAmbientConstantResolution X U A ⟶
      (_root_.OAI.AlgebraicTopology.Sheaf.OpenInjectiveResolution.TopCat.ambientConstantInjectiveResolution (TopCat.of U) A).cocomplex :=
  _root_.OAI.Algebra.Homology.LiftToInjective.CochainComplex.liftToInjectiveNat (restrictedAmbientConstantAugmentation X U A)
    (_root_.OAI.AlgebraicTopology.Sheaf.OpenInjectiveResolution.TopCat.ambientConstantInjectiveResolution (TopCat.of U) A).ι
      (fun n => (_root_.OAI.AlgebraicTopology.Sheaf.OpenInjectiveResolution.TopCat.ambientConstantInjectiveResolution (TopCat.of U) A).injective n)

instance restrictedAmbientConstantResolution_isFlasque (n : ℕ) :
    ((restrictedAmbientConstantResolution X U A).X n).IsFlasque := by
  change ((U.isOpenEmbedding.sheafPullback AddCommGrpCat).obj
    ((_root_.OAI.AlgebraicTopology.Sheaf.OpenInjectiveResolution.TopCat.ambientConstantInjectiveResolution X A).cocomplex.X n)).IsFlasque
  let : IsFlasque ((_root_.OAI.AlgebraicTopology.Sheaf.OpenInjectiveResolution.TopCat.ambientConstantInjectiveResolution X A).cocomplex.X n) :=
    @_root_.OAI.AlgebraicTopology.Sheaf.InjectiveFlasque.TopCat.injective_isFlasque _ _ ((_root_.OAI.AlgebraicTopology.Sheaf.OpenInjectiveResolution.TopCat.ambientConstantInjectiveResolution X A).injective n)
  exact _root_.OAI.AlgebraicTopology.Sheaf.OpenRestriction.TopCat.openSheafRestriction_isFlasque X U _

/-- 设 `U` 是拓扑空间 `X` 中的开集，包含映射为 `j`，并设 `A` 为阿贝尔群。
对于选定的内射解消 `I`，其所解消的层为 `A_X`，这个上链映射 `I → j_*(I|_U)` 将截面限制
到 `U`。在次数 `q` 处，对开集 `V`，该映射为 `I^q(V) → I^q(V ∩ U)`。 -/
def ambientInjectiveRestriction :
    (_root_.OAI.AlgebraicTopology.Sheaf.OpenInjectiveResolution.TopCat.ambientConstantInjectiveResolution X A).cocomplex ⟶
      ((pushforward AddCommGrpCat U.inclusion').mapHomologicalComplex (.up ℕ)).obj
        (restrictedAmbientConstantResolution X U A) where
  f n := (_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.toOpenRestrictionPushforward X U).app
    ((_root_.OAI.AlgebraicTopology.Sheaf.OpenInjectiveResolution.TopCat.ambientConstantInjectiveResolution X A).cocomplex.X n)
  comm' i j _h := ((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.toOpenRestrictionPushforward X U).naturality
    ((_root_.OAI.AlgebraicTopology.Sheaf.OpenInjectiveResolution.TopCat.ambientConstantInjectiveResolution X A).cocomplex.d i j)).symm

/-- 设 `U` 是拓扑空间 `X` 中的开集，包含映射为 `j`，并设 `A` 为阿贝尔群。
给定所选的内射解消 `I,J`，它们分别解消常值层 `A_X,A_U`。映射 `I →
j_*J` 是限制映射与比较映射 `I|_U → J` 的直像的复合，后一个比较映射延拓了
`A_U` 的恒等映射。 -/
def ambientToOpenInjectiveResolution :
    (_root_.OAI.AlgebraicTopology.Sheaf.OpenInjectiveResolution.TopCat.ambientConstantInjectiveResolution X A).cocomplex ⟶
      ((pushforward AddCommGrpCat U.inclusion').mapHomologicalComplex (.up ℕ)).obj
        (_root_.OAI.AlgebraicTopology.Sheaf.OpenInjectiveResolution.TopCat.ambientConstantInjectiveResolution (TopCat.of U) A).cocomplex :=
  ambientInjectiveRestriction X U A ≫
    ((pushforward AddCommGrpCat U.inclusion').mapHomologicalComplex (.up ℕ)).map
      (restrictedAmbientToOpenResolution X U A)

/-- 设 `U` 是拓扑空间 `X` 中的开集，包含映射为 `j`，并设 `A` 为阿贝尔群。
给定所选的内射解消 `I,J`，它们分别解消常值层 `A_X,A_U`。映射
`Γ(U,I|_U) → Γ(U,J)` 由对延拓 `A_U` 上恒等映射的比较映射取截面得到。两端
均表示为沿 `j` 的直像的整体截面。 -/
def globalRestrictedAmbientToOpenResolution :
    ((_root_.OAI.AlgebraicTopology.Sheaf.FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X).mapHomologicalComplex
      (.up ℕ)).obj
        (((pushforward AddCommGrpCat U.inclusion').mapHomologicalComplex (.up ℕ)).obj
          (restrictedAmbientConstantResolution X U A)) ⟶
    ((_root_.OAI.AlgebraicTopology.Sheaf.FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X).mapHomologicalComplex
      (.up ℕ)).obj
        (((pushforward AddCommGrpCat U.inclusion').mapHomologicalComplex (.up ℕ)).obj
          (_root_.OAI.AlgebraicTopology.Sheaf.OpenInjectiveResolution.TopCat.ambientConstantInjectiveResolution (TopCat.of U) A).cocomplex) :=
  ((_root_.OAI.AlgebraicTopology.Sheaf.FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X).mapHomologicalComplex
    (.up ℕ)).map
      (((pushforward AddCommGrpCat U.inclusion').mapHomologicalComplex (.up ℕ)).map
        (restrictedAmbientToOpenResolution X U A))

end TopCat
end

end

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.TopologicalSpace Opposite

namespace CochainComplex
open _root_.CochainComplex

variable {C : Type*} [Category* C] [Abelian C]

variable {A K I : CochainComplex C ℕ} (a : A ⟶ K) [Mono a] [QuasiIso a]
  (r : A ⟶ I) (hI : ∀ n, Injective (I.X n))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
lemma comp_liftToInjectiveNat : a ≫ _root_.OAI.Algebra.Homology.LiftToInjective.CochainComplex.liftToInjectiveNat a r hI = r := by
  let := _root_.OAI.Algebra.Homology.LiftToInjective.CochainComplex.mono_extendMap_nat a
  apply (ComplexShape.embeddingUpNat.extendFunctor C).map_injective
  rw [Functor.map_comp]
  dsimp only [_root_.OAI.Algebra.Homology.LiftToInjective.CochainComplex.liftToInjectiveNat]
  rw [Functor.map_preimage]
  exact _root_.OAI.Algebra.Homology.LiftToInjective.CochainComplex.comp_liftToInjective
    (HomologicalComplex.extendMap a ComplexShape.embeddingUpNat)
    (HomologicalComplex.extendMap r ComplexShape.embeddingUpNat)
    (_root_.OAI.Algebra.Homology.LiftToInjective.CochainComplex.injective_extend_nat I hI)

lemma liftToInjectiveNat_quasiIso [QuasiIso r] : QuasiIso (_root_.OAI.Algebra.Homology.LiftToInjective.CochainComplex.liftToInjectiveNat a r hI) := by
  have : QuasiIso (a ≫ _root_.OAI.Algebra.Homology.LiftToInjective.CochainComplex.liftToInjectiveNat a r hI) := by
    rw [comp_liftToInjectiveNat]
    infer_instance
  exact quasiIso_of_comp_left a _

end CochainComplex

section
namespace TopCat
open _root_.TopCat

variable (X : TopCat.{0}) (U : Opens X) (A : AddCommGrpCat.{0})

@[reassoc (attr := simp)]
lemma restrictedAmbientAugmentation_comp_comparison :
    restrictedAmbientConstantAugmentation X U A ≫
      restrictedAmbientToOpenResolution X U A = (_root_.OAI.AlgebraicTopology.Sheaf.OpenInjectiveResolution.TopCat.ambientConstantInjectiveResolution (TopCat.of U) A).ι :=
  _root_.OAI.AlgebraicTopology.Sheaf.OpenInjectiveTo.CochainComplex.comp_liftToInjectiveNat _ _ _

lemma restrictedAmbientToOpenResolution_quasiIso :
    QuasiIso (restrictedAmbientToOpenResolution X U A) := by
  let : QuasiIso (_root_.OAI.AlgebraicTopology.Sheaf.OpenInjectiveResolution.TopCat.ambientConstantInjectiveResolution (TopCat.of U) A).ι :=
    (_root_.OAI.AlgebraicTopology.Sheaf.OpenInjectiveResolution.TopCat.ambientConstantInjectiveResolution (TopCat.of U) A).quasiIso
  exact _root_.OAI.AlgebraicTopology.Sheaf.OpenInjectiveTo.CochainComplex.liftToInjectiveNat_quasiIso _ _ _

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- 严格归一化条件要求独立取解消后得到的限制映射延拓
常值层的限制映射。 -/
@[reassoc]
lemma ambientAugmentation_comp_openResolution :
    (_root_.OAI.AlgebraicTopology.Sheaf.OpenInjectiveResolution.TopCat.ambientConstantInjectiveResolution X A).ι ≫ ambientToOpenInjectiveResolution X U A =
      (CochainComplex.single₀ _).map (_root_.OAI.AlgebraicTopology.Support.SheafCohomology.TopCat.Sheaf.constantRestriction U.inclusion' A) ≫
        (HomologicalComplex.singleMapHomologicalComplex
          (pushforward AddCommGrpCat U.inclusion') (.up ℕ) 0).inv.app _ ≫
        ((pushforward AddCommGrpCat U.inclusion').mapHomologicalComplex (.up ℕ)).map
          (_root_.OAI.AlgebraicTopology.Sheaf.OpenInjectiveResolution.TopCat.ambientConstantInjectiveResolution (TopCat.of U) A).ι := by
  apply HomologicalComplex.Hom.ext
  funext n
  cases n with
  | zero =>
    change (_root_.OAI.AlgebraicTopology.Sheaf.OpenInjectiveResolution.TopCat.ambientConstantInjectiveResolution X A).ι.f 0 ≫
        ((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.toOpenRestrictionPushforward X U).app _ ≫
          (pushforward AddCommGrpCat U.inclusion').map
            ((restrictedAmbientToOpenResolution X U A).f 0)) =
      _root_.OAI.AlgebraicTopology.Support.SheafCohomology.TopCat.Sheaf.constantRestriction U.inclusion' A ≫
        (pushforward AddCommGrpCat U.inclusion').map
          ((_root_.OAI.AlgebraicTopology.Sheaf.OpenInjectiveResolution.TopCat.ambientConstantInjectiveResolution (TopCat.of U) A).ι.f 0)
    have hnat := (_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.toOpenRestrictionPushforward X U).naturality
      ((_root_.OAI.AlgebraicTopology.Sheaf.OpenInjectiveResolution.TopCat.ambientConstantInjectiveResolution X A).ι.f 0)
    dsimp only [Functor.id_map] at hnat
    rw [← Category.assoc, hnat]
    change ((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.toOpenRestrictionPushforward X U).app 𝓒[X; A] ≫ _) ≫ _ = _
    rw [← _root_.OAI.AlgebraicTopology.Sheaf.OpenRestriction.TopCat.constantRestriction_pushforward_constantToOpen]
    dsimp only [_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.openRestrictionPushforward, Functor.comp_map]
    simp only [Category.assoc]
    rw [← Functor.map_comp, ← Functor.map_comp]
    have h := HomologicalComplex.congr_hom
      (restrictedAmbientAugmentation_comp_comparison X U A) 0
    change (_root_.OAI.AlgebraicTopology.Sheaf.OpenRestriction.TopCat.constantOpenSheafRestrictionIso X U A).hom ≫
        (U.isOpenEmbedding.sheafPullback AddCommGrpCat).map
          ((_root_.OAI.AlgebraicTopology.Sheaf.OpenInjectiveResolution.TopCat.ambientConstantInjectiveResolution X A).ι.f 0) ≫
        (restrictedAmbientToOpenResolution X U A).f 0 =
      (_root_.OAI.AlgebraicTopology.Sheaf.OpenInjectiveResolution.TopCat.ambientConstantInjectiveResolution (TopCat.of U) A).ι.f 0 at h
    dsimp only [_root_.OAI.AlgebraicTopology.Sheaf.OpenRestriction.TopCat.constantOpenSheafRestrictionIso] at h
    exact congrArg (fun f => _root_.OAI.AlgebraicTopology.Support.SheafCohomology.TopCat.Sheaf.constantRestriction U.inclusion' A ≫
      (pushforward AddCommGrpCat U.inclusion').map f) h
  | succ n =>
    exact (HomologicalComplex.isZero_single_obj_X (.up ℕ) 0 _ (n + 1) (by omega)).eq_of_src _ _

set_option backward.isDefEq.respectTransparency false in
/-- 取整体截面后，比较映射仍为拟同构，因为在该开子空间上
两个解消的各项均为松层。 -/
theorem globalRestrictedAmbientToOpenResolution_quasiIso :
    QuasiIso (globalRestrictedAmbientToOpenResolution X U A) := by
  change QuasiIso
    (((_root_.OAI.AlgebraicTopology.Sheaf.FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor (TopCat.of U)).mapHomologicalComplex
      (.up ℕ)).map (restrictedAmbientToOpenResolution X U A))
  let : QuasiIso (restrictedAmbientToOpenResolution X U A) :=
    restrictedAmbientToOpenResolution_quasiIso X U A
  apply _root_.OAI.AlgebraicTopology.Sheaf.FlasqueExtendNat.TopCat.globalSectionsNat_map_quasiIso
  · exact restrictedAmbientConstantResolution_isFlasque X U A
  · exact fun n => @_root_.OAI.AlgebraicTopology.Sheaf.InjectiveFlasque.TopCat.injective_isFlasque _ _ ((_root_.OAI.AlgebraicTopology.Sheaf.OpenInjectiveResolution.TopCat.ambientConstantInjectiveResolution (TopCat.of U) A).injective n)

end TopCat
end

end

end OAI.AlgebraicTopology.Sheaf.OpenInjectiveTo
