import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Coefficient.FamilyComposition
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Local.ProjectiveCriterion
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 局部系数环上的多项式 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 在诺特局部系数环上，每个平坦射影闭族经任意到域的系数扩张后都具有同一个 Hilbert 多项式。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
universe u

theorem Closed.Families.FlatClosedFamily.exists_localCoefficientFieldHilbertPolynomial
    {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] {n : ℕ}
    (F : Closed.Families.FlatClosedFamily (Projective.ProjectivePresentations.affineProjectiveSpace R n)) :
    ∃ P : Polynomial ℚ, ∀ (K : Type u) [Field K] (φ : CommRingCat.of R ⟶ CommRingCat.of K),
      HilbertScheme.Presentations.Hilbert.Polynomial.GradedHilbert.HasHilbertPolynomial (Closed.Families.FlatClosedFamily.homogeneousIdeal (R := K) (n := n) (F.coefficientPullback φ)).toIdeal P := by
  let φ : CommRingCat.of R ⟶ CommRingCat.of (IsLocalRing.ResidueField R) :=
    CommRingCat.ofHom (IsLocalRing.residue R)
  obtain ⟨P, hP⟩ := HilbertScheme.Presentations.Hilbert.Existence.GradedHilbert.exists_hilbertPolynomial (Closed.Families.FlatClosedFamily.homogeneousIdeal (R := IsLocalRing.ResidueField R) (n := n) (F.coefficientPullback φ))
  have hF := (F.localCoefficientField_hilbertPolynomial_iff φ P).mp hP
  exact ⟨P, fun K _ ψ => (F.localCoefficientField_hilbertPolynomial_iff ψ P).mpr hF⟩

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
