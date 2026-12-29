import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Universal.SectionCompletenessOpen
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Coefficient.SectionIsomorphismCriteria
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Moduli.Coherence
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 恒等映射处的截面完备性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Universal.SectionCompletenessIdentity

noncomputable section

/-! 仿射基底上，恒等映射处的泛完备性
通过恒等拉回的典范比较，给出原族上
实际的系数基。 -/
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem universallyCompleteSectionFamily_id_bijective
    {S : Scheme.{u}} [IsAffine S] (X : Over S) (M : X.left.Modules)
    {r : ℕ} (s : Fin r → (Line.Bundles.structureModule X.left ⟶ M))
    (h : SectionCompletenessOpen.UniversallyCompleteSectionFamily X.hom M s (𝟙 S)) :
    Function.Bijective (Coefficient.SectionFrameCriterion.coefficientSectionLinearCombination X.hom.appTop.hom M s) := by
  have he := Coefficient.SectionIsomorphismCriteria.coefficientSections_bijective_sourceIso_iff (Over.pullbackId.app X) M s
  change Function.Bijective (Coefficient.SectionFrameCriterion.coefficientSectionLinearCombination
      (pullback.snd X.hom (𝟙 S)).appTop.hom
      ((Scheme.Modules.pullback (Over.pullbackId.hom.app X).left).obj M)
      (fun i => Ample.LineBundles.pullbackSection (Over.pullbackId.hom.app X).left (s i))) ↔ _ at he
  rw [Moduli.Coherence.pullbackId_hom_left] at he
  apply he.mp
  have hh := h S (𝟙 S)
  change Function.Bijective (Coefficient.SectionFrameCriterion.coefficientSectionLinearCombination
      (pullback.snd X.hom (𝟙 S ≫ 𝟙 S)).appTop.hom
      ((Scheme.Modules.pullback (pullback.fst X.hom (𝟙 S ≫ 𝟙 S))).obj M)
      (fun i => Ample.LineBundles.pullbackSection (pullback.fst X.hom (𝟙 S ≫ 𝟙 S)) (s i))) at hh
  rw [Category.id_comp] at hh
  exact hh

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Universal.SectionCompletenessIdentity
