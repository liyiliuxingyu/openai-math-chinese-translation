/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import HodgeConjecture.Mathlib.Algebra.Homology.Notation

import HodgeConjecture.Lemmas.Algebra.Homology.DerivedCategory.MappingCoconeShortExact

namespace OAI.Algebra.Homology.CoconeShortExactNaturality

open _root_.CochainComplex

/-! # 短正合列的典范映射锥比较的自然性 -/

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits

namespace CochainComplex
open _root_.CochainComplex
namespace mappingCocone
open _root_.CochainComplex
open _root_.CochainComplex.mappingCocone

variable {C : Type*} [Category* C] [Abelian C]
  {S T : ShortComplex (CochainComplex C ℤ)}

set_option backward.isDefEq.respectTransparency false in
/-- 设 `0 → A → B → C → 0` 为阿贝尔范畴中以整数为指标的上链复形的
短正合列。对次数 `n` 和 `m = n+1`，典范映射 `A[1] → Cone(B → C)` 诱导出
同构 `H^m(A) ≅ H^n(Cone(B → C))`。 -/
def shortExactHomologyIsoCone (S : ShortComplex (CochainComplex C ℤ))
    (hS : S.ShortExact) (n n' : ℤ) (h : 1 + n = n') :
    S.X₁.homology n' ≅ (mappingCone S.g).homology n :=
  letI : QuasiIso (_root_.OAI.Algebra.Homology.MappingCoconeShortExact.CochainComplex.mappingCocone.shiftedLiftShortComplex S) := _root_.OAI.Algebra.Homology.DerivedCategoryMapOf.CochainComplex.mappingCocone.quasiIso_shiftedLiftShortComplex S hS
  letI : IsIso (HomologicalComplex.homologyMap (_root_.OAI.Algebra.Homology.MappingCoconeShortExact.CochainComplex.mappingCocone.shiftedLiftShortComplex S) n) :=
    (quasiIsoAt_iff_isIso_homologyMap (_root_.OAI.Algebra.Homology.MappingCoconeShortExact.CochainComplex.mappingCocone.shiftedLiftShortComplex S) n).mp inferInstance
  (((HomologicalComplex.homologyFunctor C ℤᵘᵖ 0).shiftIso 1 n n' h).app S.X₁).symm ≪≫
    asIso (HomologicalComplex.homologyMap (_root_.OAI.Algebra.Homology.MappingCoconeShortExact.CochainComplex.mappingCocone.shiftedLiftShortComplex S) n)

end mappingCocone
end CochainComplex

end

end OAI.Algebra.Homology.CoconeShortExactNaturality
