/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import HodgeConjecture.Definitions.Algebra.Homology.DerivedCategory.MappingCoconeShortExact

namespace OAI.Algebra.Homology.DerivedCategoryMapOf

open _root_.CochainComplex

/-!
# 短正合列的典范同伦纤维比较

下列引理讨论的定义见模块
`HodgeConjecture.Definitions.Algebra.Homology.DerivedCategory.MappingCoconeShortExact`。
-/

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.Pretriangulated
open _root_.HomologicalComplex

namespace CochainComplex
open _root_.CochainComplex

variable {C : Type*} [Category* C] [Abelian C]

namespace mappingCone
open _root_.CochainComplex
open _root_.CochainComplex.mappingCone

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- 由拟同构诱导的映射锥之间的映射是拟同构。 -/
lemma quasiIso_map_of_quasiIso {K₁ L₁ K₂ L₂ : CochainComplex C ℤ}
    (f₁ : K₁ ⟶ L₁) (f₂ : K₂ ⟶ L₂) (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂)
    (h : f₁ ≫ b = a ≫ f₂) [QuasiIso a] [QuasiIso b] :
    QuasiIso (map f₁ f₂ a b h) := by
  let := HasDerivedCategory.standard C
  apply (DerivedCategory.isIso_Q_map_iff_quasiIso C _).1
  exact isIso₃_of_isIso₁₂
    (DerivedCategory.Q.mapTriangle.map (triangleMap f₁ f₂ a b h))
    (DerivedCategory.mappingCone_triangle_distinguished f₁)
    (DerivedCategory.mappingCone_triangle_distinguished f₂)
    (inferInstanceAs (IsIso (DerivedCategory.Q.map a)))
    (inferInstanceAs (IsIso (DerivedCategory.Q.map b)))

end mappingCone

namespace mappingCocone
open _root_.CochainComplex
open _root_.CochainComplex.mappingCocone

variable (S : ShortComplex (CochainComplex C ℤ))

lemma quasiIso_shiftedLiftShortComplex (hS : S.ShortExact) :
    QuasiIso (_root_.OAI.Algebra.Homology.MappingCoconeShortExact.CochainComplex.mappingCocone.shiftedLiftShortComplex S) := by
  have := mappingCone.quasiIso_descShortComplex hS
  have := _root_.OAI.Algebra.Homology.DerivedCategoryMapOf.CochainComplex.mappingCone.quasiIso_map_of_quasiIso
    (mappingCone.inr S.f) S.g (𝟙 _) (mappingCone.descShortComplex S) (by simp)
  dsimp only [_root_.OAI.Algebra.Homology.MappingCoconeShortExact.CochainComplex.mappingCocone.shiftedLiftShortComplex]
  infer_instance

end mappingCocone

end CochainComplex

end

end OAI.Algebra.Homology.DerivedCategoryMapOf
