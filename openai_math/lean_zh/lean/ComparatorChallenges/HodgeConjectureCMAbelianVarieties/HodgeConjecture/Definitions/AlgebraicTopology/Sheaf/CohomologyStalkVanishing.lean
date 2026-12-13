/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import HodgeConjecture.Mathlib.Algebra.Homology.Notation

import HodgeConjecture.Lemmas.AlgebraicTopology.Sheaf.HomologySection
import HodgeConjecture.Lemmas.AlgebraicTopology.Support.DerivedSectionsLocalization
import HodgeConjecture.Lemmas.AlgebraicTopology.Sheaf.FlasqueQuasiIso
import Mathlib.Algebra.Category.Grp.Zero

namespace OAI.AlgebraicTopology.Sheaf.CohomologyStalkVanishing

open _root_.TopCat
open _root_.TopCat.Sheaf

/-!
# 由共尾邻域系上的局部截面计算推出上同调层的茎消失

给定一个加法群层复形，其底预层复形的同调预层的茎
与其同调层的茎典范同构。两个比较过程都用到
正合的取茎函子。

因此，若截面复形的同调在某个共尾邻域系上消失，
则上同调层的茎也消失。这里所选邻域可以依赖于原来的
开集。这给出了从局部法切片计算推得层的支撑纯性
的一般方法。
-/

noncomputable section

open _root_.CategoryTheory Limits _root_.TopologicalSpace Opposite _root_.HomologicalComplex

universe u

section
namespace TopCat
open _root_.TopCat

open _root_.OAI.AlgebraicTopology.Singular

variable (X : TopCat.{u}) (K : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℤ)

/-- 设 `X` 为拓扑空间，`K` 为 `X` 上以整数为指标的
阿贝尔群层的上链复形。对整数 `n`，该预层将开集 `U` 映到 `H^n(K(U))`，即在
`U` 上取截面所得复形中的循环模去边界得到的群。其限制映射
由截面的限制诱导。 -/
def sectionCohomologyPresheaf (n : ℤ) : Presheaf AddCommGrpCat.{u} X :=
  (((forget AddCommGrpCat.{u} X).mapHomologicalComplex ℤᵘᵖ).obj K).homology n

/-- 设 `X` 为拓扑空间，`K` 为 `X` 上以整数为指标的
阿贝尔群层的上链复形。给定开集 `U` 和整数 `n`，这里将 `H^n(K(U))` 与
预层 `V ↦ H^n(K(V))` 在 `U` 上的值等同。这表明预层的核与余核
可在每个开集上分别计算。 -/
def sectionCohomologyPresheafOnOpenIso (n : ℤ) (U : Opens X) :
    (((_root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation X U).mapHomologicalComplex ℤᵘᵖ).obj K).homology n ≅
      (sectionCohomologyPresheaf X K n).obj (op U) :=
  let S : ShortComplex ((Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u}) :=
    ((((forget AddCommGrpCat.{u} X).mapHomologicalComplex ℤᵘᵖ).obj K).sc n)
  S.mapHomologyIso ((evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj (op U))

end TopCat
end

end

end OAI.AlgebraicTopology.Sheaf.CohomologyStalkVanishing
