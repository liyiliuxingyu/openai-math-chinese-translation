import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Coordinate.RatioRestrictions
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ProjectiveChart.RestrictionCoordinates
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 坐标比截面 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Coordinate.RatioSections

noncomputable section

/-! 把齐次坐标比实现为射影坐标图上与限制相容的正则函数。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {R : Type u} [CommRing R] {n : ℕ} (I : HomogeneousIdeal (HilbertScheme.Presentations.Hilbert.Polynomial.GradedHilbert.grading R n))

def coordinateRatioSection (s : Finset (Fin (n + 1))) (i j : Fin (n + 1)) (hi : i ∈ s) :
    Γ(Proj (HilbertScheme.Presentations.Graded.Quotient.GradedHilbert.quotientGrading I), ProjectiveChart.SectionCoordinates.coordinateProjectiveChartOpen I s) :=
  Proj.awayToSection (HilbertScheme.Presentations.Graded.Quotient.GradedHilbert.quotientGrading I) _ (HomogeneousRatios.coordinateHomogeneousRatio I s i j hi)

theorem coordinateRatioSection_self (s : Finset (Fin (n + 1))) (i : Fin (n + 1)) (hi : i ∈ s) :
    coordinateRatioSection I s i i hi = 1 := by
  unfold coordinateRatioSection
  rw [RatioCocycle.coordinateHomogeneousRatio_self]
  exact (Proj.awayToSection (HilbertScheme.Presentations.Graded.Quotient.GradedHilbert.quotientGrading I) _).hom.map_one

theorem coordinateRatioSection_comp (s : Finset (Fin (n + 1))) (i j k : Fin (n + 1))
    (hi : i ∈ s) (hj : j ∈ s) :
    coordinateRatioSection I s i j hi * coordinateRatioSection I s j k hj =
      coordinateRatioSection I s i k hi := by
  exact ((Proj.awayToSection (HilbertScheme.Presentations.Graded.Quotient.GradedHilbert.quotientGrading I) _).hom.map_mul _ _).symm.trans
    (congrArg (Proj.awayToSection (HilbertScheme.Presentations.Graded.Quotient.GradedHilbert.quotientGrading I) _)
      (RatioCocycle.coordinateHomogeneousRatio_comp I s i j k hi hj))

theorem coordinateRatioSection_restriction {s t : Finset (Fin (n + 1))} (h : s ⊆ t)
    (i j : Fin (n + 1)) (hi : i ∈ s) :
    (Proj (HilbertScheme.Presentations.Graded.Quotient.GradedHilbert.quotientGrading I)).presheaf.map (homOfLE (ProjectiveChart.RestrictionCoordinates.coordinateProjectiveChartOpen_antitone I h)).op
      (coordinateRatioSection I s i j hi) = coordinateRatioSection I t i j (h hi) := by
  have he := ConcreteCategory.congr_hom (ProjectiveChart.RestrictionCoordinates.coordinateAwayToSection_restriction I h)
    (HomogeneousRatios.coordinateHomogeneousRatio I s i j hi)
  have hf := congrArg (Proj.awayToSection (HilbertScheme.Presentations.Graded.Quotient.GradedHilbert.quotientGrading I)
    (algebraMap (HilbertScheme.Presentations.Hilbert.Polynomial.GradedHilbert.CoordinateRing R n) (HilbertScheme.Presentations.Hilbert.Polynomial.GradedHilbert.CoordinateRing R n ⧸ I.toIdeal) (HilbertScheme.Presentations.LaurentMonomials.ProjectiveCech.inversionMonomial R t)))
    (RatioRestrictions.coordinateHomogeneousRatio_restriction I h i j hi)
  exact he.symm.trans hf

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Coordinate.RatioSections
