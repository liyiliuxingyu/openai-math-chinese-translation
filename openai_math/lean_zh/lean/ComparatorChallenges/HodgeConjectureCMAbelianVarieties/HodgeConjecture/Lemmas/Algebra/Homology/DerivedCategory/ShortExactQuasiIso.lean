/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact

namespace OAI.Algebra.Homology.ShortExactQuasiIso

open _root_.CochainComplex

/-! # 复形的短正合列之间的态射在核上诱导的拟同构 -/

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Pretriangulated _root_.HomologicalComplex

namespace CochainComplex
open _root_.CochainComplex

variable {C : Type*} [Category* C] [Abelian C]

/-- 在上链复形的短正合列之间的态射中，若中间和最后的映射
都是拟同构，则第一个映射也是拟同构。 -/
lemma quasiIso_first_of_shortExact
    {S T : ShortComplex (CochainComplex C ℤ)} (f : S ⟶ T)
    (hS : S.ShortExact) (hT : T.ShortExact) [QuasiIso f.τ₂] [QuasiIso f.τ₃] :
    QuasiIso f.τ₁ := by
  let := HasDerivedCategory.standard C
  apply (DerivedCategory.isIso_Q_map_iff_quasiIso C _).mp
  exact isIso₁_of_isIso₂₃ (DerivedCategory.triangleOfSES.map hS hT f)
    (DerivedCategory.triangleOfSES_distinguished hS)
    (DerivedCategory.triangleOfSES_distinguished hT)
    (inferInstanceAs (IsIso (DerivedCategory.Q.map f.τ₂)))
    (inferInstanceAs (IsIso (DerivedCategory.Q.map f.τ₃)))

end CochainComplex

end

end OAI.Algebra.Homology.ShortExactQuasiIso
