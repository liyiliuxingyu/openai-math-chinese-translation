/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.
This file has been modified.
-/
import OAI.Algebra.Homology.Notation
import OAI.Algebra.Homology.CoconeShortExactNaturality
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 导出范畴中锥的自然性 -/

namespace OAI.Algebra.Homology.DerivedCategoryConeNaturality.CochainComplex.mappingCocone

noncomputable section

open _root_.CochainComplex

/-!
# 短正合列的典范锥比较的自然性

-/

open _root_.CategoryTheory _root_.CategoryTheory.Limits

open _root_.CochainComplex.mappingCocone

variable {C : Type*} [Category* C] [Abelian C]
  {S T : ShortComplex (CochainComplex C ℤ)}

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- 在过渡到任何导出范畴或同伦范畴之前，显式给出的移位纤维提升就已
关于短复形映射具有自然性。 -/
@[reassoc]
lemma shiftedLiftShortComplex_naturality (f : S ⟶ T) :
    f.τ₁⟦(1 : ℤ)⟧' ≫ MappingCoconeShortExact.CochainComplex.mappingCocone.shiftedLiftShortComplex T =
      MappingCoconeShortExact.CochainComplex.mappingCocone.shiftedLiftShortComplex S ≫
        mappingCone.map S.g T.g f.τ₂ f.τ₃ f.comm₂₃.symm := by
  ext n
  simp [MappingCoconeShortExact.CochainComplex.mappingCocone.shiftedLiftShortComplex, mappingCone.rotateHomotopyEquiv,
    mappingCone.map, mappingCone.lift_f _ _ _ _ n (n + 1) rfl,
    HomComplex.Cochain.leftShift, shiftFunctorObjXIso]
  simpa only [HomologicalComplex.comp_f, Category.assoc] using
    congrArg (fun g => g.f (n + 1) ≫ (mappingCone.inl T.g).v (n + 1) n (by omega))
      f.comm₁₂

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- 典范锥比较在同调上的自然性。 -/
@[reassoc]
lemma shortExactHomologyIsoCone_naturality (f : S ⟶ T)
    (hS : S.ShortExact) (hT : T.ShortExact) (n n' : ℤ) (h : 1 + n = n') :
    HomologicalComplex.homologyMap f.τ₁ n' ≫
      (CoconeShortExactNaturality.CochainComplex.mappingCocone.shortExactHomologyIsoCone T hT n n' h).hom =
    (CoconeShortExactNaturality.CochainComplex.mappingCocone.shortExactHomologyIsoCone S hS n n' h).hom ≫
      HomologicalComplex.homologyMap
        (mappingCone.map S.g T.g f.τ₂ f.τ₃ f.comm₂₃.symm) n := by
  let H := HomologicalComplex.homologyFunctor C ℤᵘᵖ 0
  change (H.shift n').map f.τ₁ ≫
      (((H.shiftIso 1 n n' h).inv.app T.X₁) ≫
        (H.shift n).map (MappingCoconeShortExact.CochainComplex.mappingCocone.shiftedLiftShortComplex T)) =
    ((H.shiftIso 1 n n' h).inv.app S.X₁ ≫
      (H.shift n).map (MappingCoconeShortExact.CochainComplex.mappingCocone.shiftedLiftShortComplex S)) ≫
      (H.shift n).map (mappingCone.map S.g T.g f.τ₂ f.τ₃ f.comm₂₃.symm)
  rw [(H.shiftIso 1 n n' h).inv.naturality_assoc f.τ₁,
    Functor.comp_map, ← Functor.map_comp, shiftedLiftShortComplex_naturality, Functor.map_comp,
    Category.assoc]

end

end OAI.Algebra.Homology.DerivedCategoryConeNaturality.CochainComplex.mappingCocone
