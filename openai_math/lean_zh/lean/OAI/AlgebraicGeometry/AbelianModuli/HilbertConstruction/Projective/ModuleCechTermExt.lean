import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.CechIntersectionCoordinates
import OAI.AlgebraicGeometry.HilbertScheme.Presentations.ModuleCech.Terms
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 模的 Čech 复形各项的外延性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.ModuleCechTermExt

noncomputable section

/-! 射影开集的有序交集上的取值决定了齐次 Čech 复形的每一项。 -/

open _root_.AlgebraicGeometry
open OAI.AlgebraicGeometry.HilbertScheme.Presentations.ModuleCech.Terms.ProjectiveCech

universe u

variable {R : Type u} [CommRing R] {n : ℕ} (I : HomogeneousIdeal (HilbertScheme.Presentations.Hilbert.Polynomial.GradedHilbert.grading R n))

theorem projectiveModuleCechTerm_ext (d : ℤ) (q : ℕ)
    (f g : HilbertScheme.Presentations.ModuleCech.Terms.ProjectiveCech.moduleCechTerm (σ := Fin (n + 1)) R (HilbertScheme.Presentations.Hilbert.Polynomial.GradedHilbert.CoordinateRing R n ⧸ I.toIdeal)
      (HilbertScheme.Presentations.Coordinate.IntegerQuotient.GradedHilbert.integerQuotientGrading I) d (q + 1))
    (h : ∀ a : Ordered.SectionCechIndices.OrderedCechIndex (ULift.{u} (Fin (n + 1))) q,
      f.val (CechIntersectionCoordinates.projectiveCechIndexFinset a) = g.val (CechIntersectionCoordinates.projectiveCechIndexFinset a)) : f = g := by
  apply (HilbertScheme.Presentations.ModuleCech.Terms.ProjectiveCech.moduleCechTermEquiv (σ := Fin (n + 1)) R (HilbertScheme.Presentations.Hilbert.Polynomial.GradedHilbert.CoordinateRing R n ⧸ I.toIdeal)
    (HilbertScheme.Presentations.Coordinate.IntegerQuotient.GradedHilbert.integerQuotientGrading I) d (q + 1)).injective
  funext s
  apply Subtype.ext
  let e : Ordered.SectionCechIndices.OrderedCechIndex (ULift.{u} (Fin (n + 1))) q ≃
      {s : Finset (Fin (n + 1)) // s.card = q + 1} := OrderedCech.LiftedIndices.orderedCechLiftedFinsetEquiv (Fin (n + 1)) q
  obtain ⟨a, rfl⟩ := e.surjective s
  exact h a

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.ModuleCechTermExt
