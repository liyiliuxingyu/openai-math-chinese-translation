import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Section.CoverGlobalGeneration
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ProjectiveCoordinate.Nonvanishing
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ProjectiveTwisting.TensorPowers
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 扭转的整体生成 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.TwistGlobalGeneration

noncomputable section

/-! 每个正的射影扭转线丛都由其齐次坐标截面的实际张量幂生成。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
universe u

variable {R : Type u} [CommRing R] {n : ℕ} (I : HomogeneousIdeal (HilbertScheme.Presentations.Hilbert.Polynomial.GradedHilbert.grading R n))

theorem projectiveTwistingBundle_positive_hasFiniteGlobalGenerators (d : ℕ) (hd : 0 < d) :
    Finite.GlobalModuleGenerators.HasFiniteGlobalGenerators (ProjectiveTwisting.Bundle.projectiveTwistingBundle I d).sheaf := by
  let s : ULift.{u} (Fin (n + 1)) →
      (Line.Bundles.structureModule (Proj (HilbertScheme.Presentations.Graded.Quotient.GradedHilbert.quotientGrading I)) ⟶ (ProjectiveTwisting.Bundle.projectiveTwistingBundle I 1).sheaf) :=
    fun i => ProjectiveCoordinate.GlobalSections.projectiveCoordinateSection I i.down
  have hs : ∀ x : Proj (HilbertScheme.Presentations.Graded.Quotient.GradedHilbert.quotientGrading I), ∃ i, x ∈ Ample.LineBundles.sectionNonvanishing (s i) := by
    intro x
    obtain ⟨i, hi⟩ := ProjectiveTwisting.Bundle.projectiveTwistingCover I x
    exact ⟨i, (ProjectiveCoordinate.Nonvanishing.projectiveCoordinateSection_nonvanishing I i.down).symm ▸ hi⟩
  exact (Section.CoverGlobalGeneration.lineBundle_tensorPower_finiteGlobalGenerators_of_cover
    (ProjectiveTwisting.Bundle.projectiveTwistingBundle I 1) s hs d hd).of_iso (ProjectiveTwisting.TensorPowers.projectiveTwistingBundle_tensorPowerIso I d)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.TwistGlobalGeneration
