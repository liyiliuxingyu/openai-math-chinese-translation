import Mathlib.Algebra.Homology.DerivedCategory.SmallShiftedHom
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ProjectiveBasic
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 投射复形的比较 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

open _root_.CochainComplex

/- 已按 HilbertConstruction 内部的定理名称作了调整。保留对
K-投射复形之间的拟同构与同伦等价的比较。 -/

universe w v u

open _root_.CategoryTheory

variable {C : Type u} [Category.{v} C] [Abelian C]

open Localization DerivedCategory

open _root_.HomologicalComplex

lemma ProjectiveBasic.CochainComplex.IsKProjective.Qh_map_bijective [HasDerivedCategory C]
    (K : CochainComplex C ℤ) (L : HomotopyCategory C (.up ℤ))
    [ProjectiveBasic.CochainComplex.IsKProjective K] :
    Function.Bijective (DerivedCategory.Qh.map :
      ((HomotopyCategory.quotient _ _).obj K ⟶ L) → _) :=
  (ProjectiveBasic.CochainComplex.IsKProjective.leftOrthogonal K).map_bijective_of_isTriangulated _ _

attribute [local instance] HasDerivedCategory.standard in
lemma ProjectiveBasic.CochainComplex.IsKProjective.quasiIso_iff {K L : CochainComplex C ℤ} [ProjectiveBasic.CochainComplex.IsKProjective K] [ProjectiveBasic.CochainComplex.IsKProjective L] (f : K ⟶ L) :
    QuasiIso f ↔ homotopyEquivalences C (.up ℤ) f := by
  refine ⟨fun _ ↦ ?_, fun hf ↦ homotopyEquivalences_le_quasiIso _ _ _ hf⟩
  rw [← HomotopyCategory.inverseImage_quotient_isomorphisms,
    MorphismProperty.inverseImage_iff, MorphismProperty.isomorphisms.iff]
  obtain ⟨g, hg⟩ := (ProjectiveBasic.CochainComplex.IsKProjective.Qh_map_bijective _ _).surjective
    ((quotientCompQhIso C).hom.app L ≫ inv (Q.map f) ≫ (quotientCompQhIso C).inv.app K)
  refine ⟨g, (ProjectiveBasic.CochainComplex.IsKProjective.Qh_map_bijective _ _).injective ?_, (ProjectiveBasic.CochainComplex.IsKProjective.Qh_map_bijective _ _).injective ?_⟩
  · simp [hg]
  · simp [hg, ← quotientCompQhIso_inv_naturality f, -NatTrans.naturality]

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
