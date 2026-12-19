import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.LocalConstancy
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 射影族的多项式 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 在连通诺特概形上的每个平坦射影族的所有域值纤维都具有同一个具体的希尔伯特多项式。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
open _root_.CategoryTheory.MonoidalCategory
universe u

theorem Closed.Families.FlatClosedFamily.exists_connectedFieldHilbertPolynomial
    {S : Scheme.{u}} [IsNoetherian S] [ConnectedSpace S] {n : ℕ}
    (F : Closed.Families.FlatClosedFamily (Projective.ProjectivePresentations.projectiveSpaceOver S n)) :
    ∃ P : Polynomial ℚ, ∀ (K : Type u) [Field K] (s : Spec (.of K) ⟶ S),
      HilbertScheme.Presentations.Hilbert.Polynomial.GradedHilbert.HasHilbertPolynomial (F.affineProjectivePullback s).homogeneousIdeal.toIdeal P := by
  let x : S := Classical.ofNonempty
  refine ⟨F.fiberHilbertPolynomial x, fun K _ s => ?_⟩
  apply (F.fieldPoint_hilbertPolynomial_iff s _).mpr
  exact F.fiberHilbertPolynomial_isLocallyConstant.apply_eq_of_isPreconnected
    isPreconnected_univ trivial trivial

theorem Connected.ProjectivePolynomial.graph_exists_connectedNoetherianHilbertPolynomial
    {S : Scheme.{u}} [IsNoetherian S] [ConnectedSpace S] {A B : Over S} {n : ℕ}
    [Flat A.hom] [LocallyOfFinitePresentation A.hom] [IsSeparated B.hom]
    (j : A ⊗ B ⟶ Projective.ProjectivePresentations.projectiveSpaceOver S n) [IsClosedImmersion j.left] (p : A ⟶ B) :
    ∃ P : Polynomial ℚ, Embedded.GraphHilbertBaseChange.HasEmbeddedGraphHilbertPolynomial j P p :=
  ((MorphismGraphFamilies.morphismGraphFamily p).reembed j).exists_connectedFieldHilbertPolynomial

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
