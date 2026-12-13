/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import HodgeConjecture.Mathlib.Algebra.Homology.Notation

import HodgeConjecture.Lemmas.AlgebraicTopology.Sheaf.OpenRestrictedVanishing

namespace OAI.AlgebraicTopology.Sheaf.OpenRestrictedLowestCohomology

open _root_.TopCat
open _root_.TopCat.Sheaf

/-!
# 环境空间开集上的最低次截面典范比较

系数复形仍定义在原来的环境空间上。利用开集限制、
由其正合性得到的同调比较以及最大开集的像所满足的等式，
可将限制后空间上的最低次比较等同于一个同构，其两端分别为
环境空间上的截面上同调与上同调层的截面群。
-/

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.TopologicalSpace Opposite

universe u

section
namespace TopCat
open _root_.TopCat

variable (X : TopCat.{u}) (U : Opens X)

/-- 设 `X` 为拓扑空间。设 `U ⊆ X` 为开集。对 `X` 上的任意阿贝尔群层 `F`，
`F|_U` 的整体截面恰为 `F` 在 `U` 上的截面。由此得到自然
同构 `Γ(U, F|_U) ≅ F(U)`。 -/
def openRestrictionTopSectionsIso :
    U.isOpenEmbedding.sheafPullback AddCommGrpCat.{u} ⋙ _root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation (TopCat.of U) ⊤ ≅
      _root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation X U :=
  NatIso.ofComponents (fun F => F.obj.mapIso
    (eqToIso (congrArg op (Opens.isOpenEmbedding_obj_top U))))
    (fun f => (f.hom.naturality _).symm)

variable (K : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℤ)

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- 设 `X` 为拓扑空间，`K` 为 `X` 上以整数为指标的
阿贝尔群层的上链复形。给定开集 `U`，这里将 `K|_U` 的整体截面复形与
原来的层在 `U` 上取值得到的复形 `K(U)` 等同。 -/
def openRestrictionTopSectionComplexIso :
    ((_root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation (TopCat.of U) ⊤).mapHomologicalComplex ℤᵘᵖ).obj
      (((U.isOpenEmbedding.sheafPullback AddCommGrpCat.{u}).mapHomologicalComplex
        ℤᵘᵖ).obj K) ≅
      ((_root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation X U).mapHomologicalComplex ℤᵘᵖ).obj K :=
  (NatIso.mapHomologicalComplex (openRestrictionTopSectionsIso X U) ℤᵘᵖ).app K

/-- 设 `X` 为拓扑空间，`K` 为 `X` 上以整数为指标的
阿贝尔群层的上链复形。给定开集 `U` 和整数 `n`，由限制的正合性得到 `𝓗^n(K|_U) ≅
𝓗^n(K)|_U`。这里给出由此诱导的二者在 `U` 上的截面群之间的同构。 -/
def openRestrictionHomologyTopSectionsIso (n : ℤ) :
    (((((U.isOpenEmbedding.sheafPullback AddCommGrpCat.{u}).mapHomologicalComplex
      ℤᵘᵖ).obj K).homology n).presheaf.obj (op (⊤ : Opens (TopCat.of U)))) ≅
        (K.homology n).presheaf.obj (op U) :=
  (_root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation (TopCat.of U) ⊤).mapIso
    ((K.sc n).mapHomologyIso (U.isOpenEmbedding.sheafPullback AddCommGrpCat.{u})) ≪≫
      (openRestrictionTopSectionsIso X U).app (K.homology n)

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- 设 `X` 为拓扑空间，`K` 为 `X` 上以整数为指标的
阿贝尔群层的上链复形。设 `U ⊆ X` 为开集。假设 `K` 在低于 `N` 的各次为零，各项均为松层，
且 `K|_U` 的上同调层在低于 `n` 次时消失。则从上闭链截面的类
到上同调层截面的典范映射就是这个同构 `H^n(K(U)) ≅
Γ(U, 𝓗^n(K))`。 -/
def openRestrictedLowestSectionCohomologyIso (N n : ℤ) [K.IsStrictlyGE N]
    (hK : ∀ j, j < n → IsZero
      ((((U.isOpenEmbedding.sheafPullback AddCommGrpCat.{u}).mapHomologicalComplex
        ℤᵘᵖ).obj K).homology j))
    (hflasque : ∀ j, (K.X j).IsFlasque) :
    (((_root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation X U).mapHomologicalComplex ℤᵘᵖ).obj K).homology n ≅
      (K.homology n).presheaf.obj (op U) :=
  let L := ((U.isOpenEmbedding.sheafPullback AddCommGrpCat.{u}).mapHomologicalComplex
    ℤᵘᵖ).obj K
  have hLF (j : ℤ) : (L.X j).IsFlasque := by
    let := hflasque j
    exact _root_.OAI.AlgebraicTopology.Sheaf.OpenRestriction.TopCat.openSheafRestriction_isFlasque X U (K.X j)
  (HomologicalComplex.homologyMapIso (openRestrictionTopSectionComplexIso X U K) n).symm ≪≫
    _root_.OAI.AlgebraicTopology.Sheaf.FlasqueLowestCohomology.TopCat.lowestSectionCohomologyIso (TopCat.of U) L N n hK hLF ⊤ ≪≫
      openRestrictionHomologyTopSectionsIso X U K n

end TopCat
end

end

end OAI.AlgebraicTopology.Sheaf.OpenRestrictedLowestCohomology
