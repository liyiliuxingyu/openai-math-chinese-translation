/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import HodgeConjecture.Mathlib.Algebra.Homology.Notation

import HodgeConjecture.Lemmas.AlgebraicTopology.Sheaf.CohomologyStalkVanishing

namespace OAI.AlgebraicTopology.Sheaf.CohomologySection

open _root_.TopCat
open _root_.TopCat.Sheaf

/-!
# 由局部截面复形的上同调类构造上同调层的典范截面

由于层化是正合的，局部截面复形的上同调预层经层化后
可与上同调层等同。将层化的单位态射与这一同构复合，
便得到从局部上同调类到层截面的典范映射。
所得目标层可用于粘合归一化的局部纯性类。

预层的同调在层化之前取，而余单位态射是原系数复形上的
层化余单位态射。
-/

noncomputable section

open _root_.CategoryTheory Limits _root_.TopologicalSpace Opposite _root_.HomologicalComplex

universe u

section
namespace TopCat
open _root_.TopCat

variable (X : TopCat.{u}) (K : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℤ)

/-- 设 `X` 为拓扑空间，`K` 为 `X` 上以整数为指标的
阿贝尔群层的上链复形。对整数 `n`，这里将 `U ↦ H^n(K(U))` 的层化与
上同调层 `𝓗^n(K) = ker(d^n)/im(d^{n-1})` 等同，其中商在层范畴中取。 -/
def sectionCohomologyPresheafSheafificationIso (n : ℤ) :
    (presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
      (_root_.OAI.AlgebraicTopology.Sheaf.CohomologyStalkVanishing.TopCat.sectionCohomologyPresheaf X K n) ≅ K.homology n :=
  let P : CochainComplex ((Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u}) ℤ :=
    ((forget AddCommGrpCat.{u} X).mapHomologicalComplex ℤᵘᵖ).obj K
  let S : ShortComplex ((Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u}) := P.sc n
  let e := NatIso.mapHomologicalComplex
    (asIso (sheafificationAdjunction (Opens.grothendieckTopology X) AddCommGrpCat.{u}).counit)
    ℤᵘᵖ
  (S.mapHomologyIso
    (presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})).symm ≪≫
      homologyMapIso (e.app K) n

/-- 设 `X` 为拓扑空间，`K` 为 `X` 上以整数为指标的
阿贝尔群层的上链复形。对整数 `n`，这个从预层 `U ↦ H^n(K(U))` 到
`𝓗^n(K)` 的底预层的态射，将上闭链截面的类映到它在商层
`ker(d^n)/im(d^{n-1})` 中的像。 -/
def sectionCohomologyPresheafToSheaf (n : ℤ) :
    _root_.OAI.AlgebraicTopology.Sheaf.CohomologyStalkVanishing.TopCat.sectionCohomologyPresheaf X K n ⟶ (K.homology n).obj :=
  toSheafify (Opens.grothendieckTopology X) _ ≫
    (sectionCohomologyPresheafSheafificationIso X K n).hom.hom

/-- 设 `X` 为拓扑空间，`K` 为 `X` 上以整数为指标的
阿贝尔群层的上链复形。给定开集 `U` 和整数 `n`，这里的典范映射 `H^n(K(U)) → Γ(U,
𝓗^n(K))` 将上闭链截面映到它在上同调层中的类，
而上同调层是循环层对边界层的商层。 -/
def sectionCohomologyToSheafSection (n : ℤ) (U : Opens X) :
    (((_root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation X U).mapHomologicalComplex ℤᵘᵖ).obj K).homology n ⟶
      (K.homology n).presheaf.obj (op U) :=
  (_root_.OAI.AlgebraicTopology.Sheaf.CohomologyStalkVanishing.TopCat.sectionCohomologyPresheafOnOpenIso X K n U).hom ≫
    (sectionCohomologyPresheafToSheaf X K n).app (op U)

set_option backward.isDefEq.respectTransparency false in
/-- 从预层到层的典范类映射在每个茎上都诱导同构。 -/
instance sectionCohomologyPresheafToSheaf_stalk_isIso (n : ℤ) (x : X) :
    IsIso ((Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      (sectionCohomologyPresheafToSheaf X K n)) := by
  let := Presheaf.stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat.{u}
    (_root_.OAI.AlgebraicTopology.Sheaf.CohomologyStalkVanishing.TopCat.sectionCohomologyPresheaf X K n)
  dsimp only [sectionCohomologyPresheafToSheaf]
  rw [Functor.map_comp]
  infer_instance

end TopCat
end

end

end OAI.AlgebraicTopology.Sheaf.CohomologySection
