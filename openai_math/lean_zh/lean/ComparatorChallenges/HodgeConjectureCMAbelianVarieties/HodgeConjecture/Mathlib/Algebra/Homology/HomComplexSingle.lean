/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
import Mathlib.Algebra.Homology.Additive
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic

import HodgeConjecture.Mathlib.Algebra.Homology.Notation

namespace OAI.Algebra.Homology.HomComplexSingle

open _root_.CochainComplex
open _root_.CochainComplex.HomComplex

/-!
# 从集中在零次的对象出发的 Hom 复形

给定对象 `X` 与上链复形 `K`，从 `X[0]` 到 `K` 的 Hom 复形就是
复形 `n ↦ Hom(X, K^n)`。
-/

noncomputable section

open _root_.CategoryTheory Limits

namespace CochainComplex
open _root_.CochainComplex
namespace HomComplex
open _root_.CochainComplex
open _root_.CochainComplex.HomComplex

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.isDefEq.respectTransparency false in
/-- 设 `C` 是有零对象的预加性范畴，`X` 是其中的对象，`K` 是 `C` 中以整数为指标的
上链复形。这里把从 `X[0]` 到 `K` 的 Hom 复形与阿贝尔群复形
 `n ↦ Hom_C(X, K^n)` 等同起来，后者的微分是与
 `K` 的微分作后合成。 -/
def fromSingleZeroIsoPreadditiveCoyoneda (X : C) (K : CochainComplex C ℤ) :
    CochainComplex.HomComplex ((CochainComplex.singleFunctor C 0).obj X) K ≅
      ((preadditiveCoyoneda.obj (.op X)).mapHomologicalComplex
        ℤᵘᵖ).obj K :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (Cochain.fromSingleEquiv (p := 0) (q := n) (n := n)
      (zero_add n)).toAddCommGrpIso)
    (by
      intro i j hij
      apply AddCommGrpCat.hom_ext
      ext z
      obtain ⟨f, rfl⟩ := Cochain.fromSingleMk_surjective z i (zero_add i)
      have he : Cochain.fromSingleEquiv (zero_add j)
          (CochainComplex.HomComplex.δ i j
            (Cochain.fromSingleMk f (zero_add i))) = f ≫ K.d i j := by
        rw [Cochain.δ_fromSingleMk f (zero_add i) j j (zero_add j)]
        simp
      have hleft : (preadditiveCoyoneda.obj (.op X)).map (K.d i j)
          (Cochain.fromSingleEquiv (zero_add i)
            (Cochain.fromSingleMk f (zero_add i))) = f ≫ K.d i j := by
        rw [Cochain.fromSingleEquiv_fromSingleMk]
        rfl
      have hcalc := hleft.trans he.symm
      simp only [AddCommGrpCat.comp_apply, AddEquiv.toAddCommGrpIso_hom,
        Functor.mapHomologicalComplex_obj_d]
      convert hcalc using 1 <;> rfl)

end HomComplex
end CochainComplex

end

end OAI.Algebra.Homology.HomComplexSingle
