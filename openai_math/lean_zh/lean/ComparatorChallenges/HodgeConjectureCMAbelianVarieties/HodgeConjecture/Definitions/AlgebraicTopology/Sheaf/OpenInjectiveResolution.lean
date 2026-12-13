/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import HodgeConjecture.Lemmas.AlgebraicTopology.Sheaf.OpenRestriction
import HodgeConjecture.Mathlib.Algebra.Homology.LiftToInjective
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives

namespace OAI.AlgebraicTopology.Sheaf.OpenInjectiveResolution

open _root_.TopCat
open _root_.TopCat.Sheaf

/-!
# 环境空间上的解消与开子空间上的解消的比较

在开子空间上，沿限制后的增广映射提升比较映射。
由开集限制的正合性和归一化的常值层比较可证，
此增广映射是单态的拟同构。
-/

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.TopologicalSpace Opposite


section
namespace TopCat
open _root_.TopCat

variable (X : TopCat.{0}) (U : Opens X) (A : AddCommGrpCat.{0})

set_option backward.isDefEq.respectTransparency false in
/-- 设 `X` 为拓扑空间，`A` 为阿贝尔群。这里为 `X` 上的 `A` 值局部常值函数层选取了内射解消
`A_X → I^•`，其指标取遍非负
整数。 -/
def ambientConstantInjectiveResolution :
    InjectiveResolution (C := Sheaf AddCommGrpCat.{0} X)
      𝓒[X; A] :=
  injectiveResolution (C := Sheaf AddCommGrpCat.{0} X) _

end TopCat
end

end

end OAI.AlgebraicTopology.Sheaf.OpenInjectiveResolution
