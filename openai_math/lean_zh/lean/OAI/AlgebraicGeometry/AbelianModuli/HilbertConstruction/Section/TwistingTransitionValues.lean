import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Section.QuotientCoordinatePullback
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.TwistPullbackValues
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 扭转层过渡函数的值 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Section.TwistingTransitionValues

noncomputable section

/-! 沿由截面定义的映射拉回射影空间上一次扭转层的余循环，得到截面标架的过渡函数。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {X S : Scheme.{u}} {M : X.Modules} {n : ℕ} (f : X ⟶ S)
variable (s : Fin (n + 1) → (Line.Bundles.structureModule X ⟶ M))
variable (hs : ∀ x : X, ∃ i, x ∈ Ample.LineBundles.sectionNonvanishing (s i))
variable (I : HomogeneousIdeal (HilbertScheme.Presentations.Hilbert.Polynomial.GradedHilbert.grading Γ(S, ⊤) n)) (m : X ⟶ Proj (HilbertScheme.Presentations.Graded.Quotient.GradedHilbert.quotientGrading I))
variable (hm : m ≫ HilbertScheme.Presentations.Projective.Quotient.GradedHilbert.projectiveQuotientInclusion I = SectionsProjectiveMorphism.sectionAbsoluteMorphism f s hs)

include hm

theorem sectionQuotient_twistingTransition (V : X.Opens) (i j : ULift.{u} (Fin (n + 1)))
    (hi : V ≤ m ⁻¹ᵁ ProjectiveChart.SectionCoordinates.coordinateProjectiveChartOpen I {i.down})
    (hj : V ≤ m ⁻¹ᵁ ProjectiveChart.SectionCoordinates.coordinateProjectiveChartOpen I {j.down})
    (hsi : V ≤ Ample.LineBundles.sectionNonvanishing (s i.down)) :
    ((((ProjectiveTwisting.Bundle.projectiveTwistingTransitions I 1).pullback m).value V i j hi hj).val) =
      ComponentRatios.sectionComponentRatio (s i.down) (s j.down) V hsi :=
  (Projective.TwistPullbackValues.projectiveTwistingPullback_singleton I m V i j hi hj).trans
    (QuotientCoordinatePullback.sectionQuotient_coordinate_pullback f s hs I m hm i.down j.down V hi hsi)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Section.TwistingTransitionValues
