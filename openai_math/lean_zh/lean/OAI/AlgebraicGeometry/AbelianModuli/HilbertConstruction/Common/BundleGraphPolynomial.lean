import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.PowerEmbedding.GraphTwisting
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 线丛与图像的多项式 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 对线丛的外张量平方取一个固定的幂嵌入，就能为所有保持该线丛的自态射得到同一个实际嵌入的图像的希尔伯特多项式。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry
open _root_.CategoryTheory.MonoidalCategory

universe u

variable {K : Type u} [Field K] {A : Over (Spec (.of K))}
variable [Flat A.hom] [LocallyOfFinitePresentation A.hom] [IsSeparated A.hom]
variable (L : Line.Bundles.LineBundle A.left)
variable (E : Power.ProjectiveEmbeddings.PowerProjectiveEmbedding (Graph.ExternalTensorBundle.externalTensorBundle L L) (A ⊗ A).hom)

def Common.BundleGraphPolynomial.identityPullbackLineBundleIso : (L.pullback (𝟙 A : A ⟶ A).left).sheaf ≅ L.sheaf :=
  (Scheme.Modules.pullbackId A.left).app L.sheaf

theorem Power.ProjectiveEmbeddings.PowerProjectiveEmbedding.tensorSquarePower_hilbertPolynomial_exists :
    ∃ P : Polynomial ℚ, ((L.tensor L).tensorPower E.degree).HasSectionHilbertPolynomial A.hom P := by
  let j := E.relativeMorphism L L
  let i := MorphismGraphFamilies.familyGraph (𝟙 A) ≫ j
  have : IsClosedImmersion j.left := E.closedImmersion
  have : IsClosedImmersion i.left :=
    inferInstanceAs (IsClosedImmersion ((MorphismGraphFamilies.familyGraph (𝟙 A)).left ≫ j.left))
  obtain ⟨P, hP⟩ := Relative.EmbeddingIntrinsic.relativeEmbedding_intrinsicHilbertPolynomial_exists i
  exact ⟨P, (Line.Bundles.LineBundle.hasSectionHilbertPolynomial_iff_of_sheafIso A.hom
    ((RelativeProjective.TwistingBundle.relativeProjectiveTwistingBundle (Spec (.of K)) E.dimension).pullback i.left)
    ((L.tensor L).tensorPower E.degree)
    (E.graphTwistingBundleIso L L (𝟙 A) (Common.BundleGraphPolynomial.identityPullbackLineBundleIso L)) P).mp hP⟩

theorem Power.ProjectiveEmbeddings.PowerProjectiveEmbedding.exists_common_graphHilbertPolynomial :
    ∃ P : Polynomial ℚ, ∀ p : A ⟶ A,
      Nonempty ((L.pullback p.left).sheaf ≅ L.sheaf) → Embedded.GraphHilbertBaseChange.HasEmbeddedGraphHilbertPolynomial (E.relativeMorphism L L) P p := by
  obtain ⟨P, hP⟩ := E.tensorSquarePower_hilbertPolynomial_exists L
  refine ⟨P, fun p hp => ?_⟩
  obtain ⟨e⟩ := hp
  exact (E.graphHilbertPolynomial_iff L L p e P).mpr hP

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
