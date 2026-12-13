/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import HodgeConjecture.Mathlib.Algebra.Homology.Notation

import HodgeConjecture.Lemmas.Algebra.Homology.DerivedCategory.MappingCoconeShortExact

namespace OAI.Algebra.Homology.MappingConeMapNaturality

open _root_.CochainComplex
open _root_.CochainComplex.mappingCone

/-! # 映射锥之间的映射与加性比较的自然性 -/

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.HomologicalComplex

namespace CochainComplex
open _root_.CochainComplex
namespace mappingCone
open _root_.CochainComplex
open _root_.CochainComplex.mappingCone

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  {K L K' L' : CochainComplex C ℤ}

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- 一般的同伦余纤维函子将箭头范畴中的态射映为标准的映射锥之间的
映射，其非对角同伦分量为零。 -/
lemma mapArrowHom_eq_map (f : K ⟶ L) (g : K' ⟶ L')
    (a : K ⟶ K') (b : L ⟶ L') (h : f ≫ b = a ≫ g) :
    homotopyCofiber.mapArrowHom f g
      (fun j => ⟨j - 1, ComplexShape.up_mk _ _ (by omega)⟩)
      (Arrow.homMk a b h.symm) = map f g a b h := by
  ext n
  simp [ext_from_iff _ (n + 1) n rfl, map]
  constructor
  · change homotopyCofiber.inlX f (n + 1) n _ ≫ _ = _
    simp [homotopyCofiber.mapArrowHom,
      homotopyCofiber.inrCompHomotopy_hom _ _ (n + 1) n
        (ComplexShape.up_mk _ _ (by omega)), inl]
  · change homotopyCofiber.inrX f n ≫ _ = _
    simp [homotopyCofiber.mapArrowHom, inr]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- 经加性函子的典范比较同构识别后，将加性函子应用于映射锥之间的映射，
与先应用函子再取映射锥之间的映射所得的结果一致。 -/
@[reassoc]
lemma mapHomologicalComplexIso_naturality (f : K ⟶ L) (g : K' ⟶ L')
    (a : K ⟶ K') (b : L ⟶ L') (h : f ≫ b = a ≫ g)
    (F : C ⥤ D) [F.Additive] :
    (F.mapHomologicalComplex ℤᵘᵖ).map (map f g a b h) ≫
      (mapHomologicalComplexIso g F).hom =
    (mapHomologicalComplexIso f F).hom ≫
      map ((F.mapHomologicalComplex ℤᵘᵖ).map f)
        ((F.mapHomologicalComplex ℤᵘᵖ).map g)
        ((F.mapHomologicalComplex ℤᵘᵖ).map a)
        ((F.mapHomologicalComplex ℤᵘᵖ).map b)
        (by rw [← Functor.map_comp, h, Functor.map_comp]) := by
  ext n
  simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f]
  rw [ext_to_iff _ n (n + 1) rfl]
  simp only [mapHomologicalComplexIso, Hom.isoOfComponents_hom_f,
    mapHomologicalComplexXIso_eq _ F n (n + 1) rfl,
    mapHomologicalComplexXIso'_hom]
  constructor <;>
    simp only [map, desc_f _ _ _ _ n (n + 1) rfl, Category.assoc,
      Preadditive.add_comp, Preadditive.comp_add,
      inl_v_fst_v_assoc, inr_f_fst_v_assoc, inl_v_snd_v_assoc, inr_f_snd_v_assoc,
      inl_v_fst_v, inr_f_fst_v, inl_v_snd_v, inr_f_snd_v,
      HomComplex.Cochain.zero_cochain_comp_v, HomComplex.Cochain.ofHom_v,
      HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
      Functor.mapHomologicalComplex_obj_X,
      zero_comp, comp_zero, add_zero, zero_add, Category.comp_id,
      ← Functor.map_comp_assoc]

end mappingCone
end CochainComplex

end

end OAI.Algebra.Homology.MappingConeMapNaturality
