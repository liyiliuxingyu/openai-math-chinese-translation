/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
This file has been modified.
-/
import Mathlib.CategoryTheory.Limits.FormalCoproducts.Basic
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 形式余积求值的可加性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.FormalCoproductEvaluationAdditive

noncomputable section

/-!
# 形式余积求值的可加性

当目标范畴为预可加范畴时，利用乘积把预层延拓到形式余积上，
所得延拓是可加的。
-/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.Limits.FormalCoproduct Opposite

universe v w v' u u'

instance formalCoproductEvalOp_additive
    {C : Type u} [Category.{v} C]
    {A : Type u'} [Category.{v'} A] [Preadditive A]
    [HasProducts.{w} A] :
    (evalOp.{w} C A).Additive where
  map_add := by
    intro F G α β
    apply NatTrans.ext
    funext Z
    change CategoryTheory.Limits.Pi.map (fun i : Z.unop.I ↦
        (α + β).app (op (Z.unop.obj i))) =
      CategoryTheory.Limits.Pi.map (fun i : Z.unop.I ↦ α.app (op (Z.unop.obj i))) +
        CategoryTheory.Limits.Pi.map (fun i : Z.unop.I ↦ β.app (op (Z.unop.obj i)))
    apply CategoryTheory.Limits.Pi.hom_ext
    intro i
    rw [CategoryTheory.Limits.Pi.map_π, Preadditive.add_comp, CategoryTheory.Limits.Pi.map_π, CategoryTheory.Limits.Pi.map_π]
    exact Preadditive.comp_add
      (∏ᶜ fun i : Z.unop.I ↦ F.obj (op (Z.unop.obj i)))
      (F.obj (op (Z.unop.obj i))) (G.obj (op (Z.unop.obj i)))
      (CategoryTheory.Limits.Pi.π (fun i : Z.unop.I ↦ F.obj (op (Z.unop.obj i))) i)
      (α.app (op (Z.unop.obj i))) (β.app (op (Z.unop.obj i)))

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.FormalCoproductEvaluationAdditive
