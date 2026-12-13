/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import HodgeConjecture.Lemmas.AlgebraicTopology.Sheaf.OpenRestriction
import Mathlib.CategoryTheory.Sites.CoverLifting

namespace OAI.AlgebraicTopology.Sheaf.OpenSheafification

open _root_.TopCat
open _root_.Topology
open _root_.Topology.IsOpenEmbedding

/-! # 层化与限制到开集可交换

取开集的像的函子能提升覆盖筛。由此得到的层化
比较映射是限制后的单位态射经层化的提升。
-/

noncomputable section

open _root_.CategoryTheory _root_.TopologicalSpace Opposite

universe u

namespace Topology
open _root_.Topology
namespace IsOpenEmbedding
open _root_.Topology
open _root_.Topology.IsOpenEmbedding

variable {X Y : TopCat.{u}} {f : X ⟶ Y} (hf : IsOpenEmbedding f)

/-- 开集的像上的覆盖筛拉回后在开子空间上仍为
覆盖筛。 -/
lemma functor_isCocontinuous :
    hf.functor.IsCocontinuous (Opens.grothendieckTopology X)
      (Opens.grothendieckTopology Y) where
  cover_lift {U S} hS x hx := by
    obtain ⟨V, i, hV, hxV⟩ := hS (f x) ⟨x, hx, rfl⟩
    let V' := (Opens.map f).obj V
    have hle : V' ≤ U := by
      intro y hy
      obtain ⟨z, hz, hzy⟩ := i.le hy
      exact hf.injective hzy ▸ hz
    exact ⟨V', homOfLE hle, S.downward_closed hV (homOfLE (Set.image_preimage_subset f V)), hxV⟩

end IsOpenEmbedding
end Topology

section
namespace TopCat
open _root_.TopCat

variable (X : TopCat.{u}) (U : Opens X)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- 设 `U` 是拓扑空间 `X` 中的开集，`P` 是 `X` 上的阿贝尔群预层。这个
自然同构 `(P⁺⁺)|_U ≅ (P|_U)⁺⁺` 将 `P` 的层化的限制
与其限制的层化等同。 -/
def openRestrictionSheafificationIso (P : Presheaf AddCommGrpCat.{u} X) :
    (presheafToSheaf (Opens.grothendieckTopology (TopCat.of U)) AddCommGrpCat).obj
      (U.isOpenEmbedding.functor.op ⋙ P) ≅
    (U.isOpenEmbedding.sheafPullback AddCommGrpCat).obj
      ((presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat).obj P) :=
  letI : U.isOpenEmbedding.functor.IsContinuous
      (Opens.grothendieckTopology (TopCat.of U)) (Opens.grothendieckTopology X) :=
    U.isOpenEmbedding.functor_isContinuous
  letI : U.isOpenEmbedding.functor.IsCocontinuous
      (Opens.grothendieckTopology (TopCat.of U)) (Opens.grothendieckTopology X) :=
    (_root_.OAI.AlgebraicTopology.Sheaf.OpenSheafification.Topology.IsOpenEmbedding.functor_isCocontinuous U.isOpenEmbedding)
  (U.isOpenEmbedding.functor.pushforwardContinuousSheafificationCompatibility
    AddCommGrpCat (Opens.grothendieckTopology (TopCat.of U))
      (Opens.grothendieckTopology X)).app P

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- 比较映射由限制后的层化单位态射归一化。 -/
@[reassoc]
lemma toSheafify_openRestrictionSheafificationIso (P : Presheaf AddCommGrpCat.{u} X) :
    toSheafify (Opens.grothendieckTopology (TopCat.of U))
        (U.isOpenEmbedding.functor.op ⋙ P) ≫
      (openRestrictionSheafificationIso X U P).hom.hom =
    Functor.whiskerLeft U.isOpenEmbedding.functor.op
      (toSheafify (Opens.grothendieckTopology X) P) := by
  let : U.isOpenEmbedding.functor.IsContinuous
      (Opens.grothendieckTopology (TopCat.of U)) (Opens.grothendieckTopology X) :=
    U.isOpenEmbedding.functor_isContinuous
  let : U.isOpenEmbedding.functor.IsCocontinuous
      (Opens.grothendieckTopology (TopCat.of U)) (Opens.grothendieckTopology X) :=
    (_root_.OAI.AlgebraicTopology.Sheaf.OpenSheafification.Topology.IsOpenEmbedding.functor_isCocontinuous U.isOpenEmbedding)
  exact U.isOpenEmbedding.functor.toSheafify_pullbackSheafificationCompatibility
    AddCommGrpCat (Opens.grothendieckTopology (TopCat.of U))
      (Opens.grothendieckTopology X) P

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
@[reassoc]
lemma openRestrictionSheafificationIso_naturality
    {P Q : Presheaf AddCommGrpCat.{u} X} (f : P ⟶ Q) :
    (presheafToSheaf (Opens.grothendieckTopology (TopCat.of U)) AddCommGrpCat).map
        (Functor.whiskerLeft U.isOpenEmbedding.functor.op f) ≫
      (openRestrictionSheafificationIso X U Q).hom =
    (openRestrictionSheafificationIso X U P).hom ≫
      (U.isOpenEmbedding.sheafPullback AddCommGrpCat).map
        ((presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat).map f) := by
  let : U.isOpenEmbedding.functor.IsContinuous
      (Opens.grothendieckTopology (TopCat.of U)) (Opens.grothendieckTopology X) :=
    U.isOpenEmbedding.functor_isContinuous
  let : U.isOpenEmbedding.functor.IsCocontinuous
      (Opens.grothendieckTopology (TopCat.of U)) (Opens.grothendieckTopology X) :=
    (_root_.OAI.AlgebraicTopology.Sheaf.OpenSheafification.Topology.IsOpenEmbedding.functor_isCocontinuous U.isOpenEmbedding)
  exact (U.isOpenEmbedding.functor.pushforwardContinuousSheafificationCompatibility
    AddCommGrpCat (Opens.grothendieckTopology (TopCat.of U))
      (Opens.grothendieckTopology X)).hom.naturality f

end TopCat
end

end

end OAI.AlgebraicTopology.Sheaf.OpenSheafification
