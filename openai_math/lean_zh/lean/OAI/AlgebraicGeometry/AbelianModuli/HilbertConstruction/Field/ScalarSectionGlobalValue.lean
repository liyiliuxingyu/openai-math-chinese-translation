import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Coefficient.ScalarSections
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 标量截面的整体取值 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Field.ScalarSectionGlobalValue

noncomputable section

/-! 系数标量截面在实际整体模中取预期的值。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

theorem coefficientScalarSection_globalValue
    {K : Type u} [Field K] {X : Scheme.{u}} (p : X ⟶ Spec (.of K))
    {M : X.Modules} (c : K) (s : Line.Bundles.structureModule X ⟶ M) :
    Global.Sections.moduleSectionHomEquiv M (Coefficient.ScalarSections.coefficientScalarSection p c s) =
      Coefficient.ModulePresheaf.schemeCoefficientMap p c • Global.Sections.moduleSectionHomEquiv M s := by
  have h := Coefficient.ScalarSections.coefficientScalarSection_value p c s
  change Global.Sections.moduleSectionHomEquiv M (Coefficient.ScalarSections.coefficientScalarSection p c s) =
    (X.presheaf.map (𝟙 (.op (⊤ : X.Opens))) (Coefficient.ModulePresheaf.schemeCoefficientMap p c)) • Global.Sections.moduleSectionHomEquiv M s at h
  simpa only [X.presheaf.map_id, CommRingCat.id_apply] using h

theorem schemeCoefficientMap_globalValue
    {K : Type u} [Field K] {X : Scheme.{u}} (p : X ⟶ Spec (.of K))
    (c : Γ(Spec (.of K), ⊤)) :
    Coefficient.ModulePresheaf.schemeCoefficientMap p ((Scheme.ΓSpecIso (.of K)).hom c) = p.appTop c := by
  have h := ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of K)).hom_inv_id c
  exact congrArg p.appTop h

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Field.ScalarSectionGlobalValue
