import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Single.DegreeIdealRelations
import OAI.AlgebraicGeometry.HilbertScheme.Presentations.DegreeGeneratedIdeal
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 单一次数生成的关系 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.DegreeGeneratedRelations

noncomputable section

/-! 一致射影生成中使用的、由同次元素生成的具体理想满足有限个开集条件。 -/

open OAI.AlgebraicGeometry.HilbertScheme.Presentations.DegreeGeneratedIdeal.GradedHilbert

universe u

variable {R : Type u} [CommRing R] {n : ℕ}
variable (I : HomogeneousIdeal (HilbertScheme.Presentations.Hilbert.Polynomial.GradedHilbert.grading R n)) (N : ℕ)

theorem degreeGeneratedIdeal_span_relations :
    (HilbertScheme.Presentations.DegreeGeneratedIdeal.GradedHilbert.degreeGeneratedIdeal I N).toIdeal = Ideal.span
      ((Homogeneous.IdealIncidence.homogeneousDegreeRelations I N).map (HilbertScheme.Presentations.Hilbert.Polynomial.GradedHilbert.grading R n N).subtype : Set (HilbertScheme.Presentations.Hilbert.Polynomial.GradedHilbert.CoordinateRing R n)) := by
  apply congrArg Ideal.span
  apply Set.ext
  intro f
  constructor
  · rintro ⟨hf, hI⟩
    exact ⟨⟨f, hf⟩, hI, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p.property, hp⟩

theorem degreeGeneratedIdeal_relations_below (d : ℕ) (hd : d < N) :
    Homogeneous.IdealIncidence.homogeneousDegreeRelations (HilbertScheme.Presentations.DegreeGeneratedIdeal.GradedHilbert.degreeGeneratedIdeal I N) d = ⊥ :=
  Single.DegreeIdealRelations.singleDegreeIdeal_relations_below N (Homogeneous.IdealIncidence.homogeneousDegreeRelations I N) _
    (degreeGeneratedIdeal_span_relations I N) d hd

theorem degreeGeneratedIdeal_relations_succ (d : ℕ) (hd : N ≤ d) :
    Homogeneous.IdealIncidence.homogeneousDegreeRelations (HilbertScheme.Presentations.DegreeGeneratedIdeal.GradedHilbert.degreeGeneratedIdeal I N) (d + 1) =
      ⨆ i : Fin (n + 1), (Homogeneous.IdealIncidence.homogeneousDegreeRelations (HilbertScheme.Presentations.DegreeGeneratedIdeal.GradedHilbert.degreeGeneratedIdeal I N) d).map
        (Homogeneous.MultiplicationMatrices.homogeneousMultiplyX R (Fin (n + 1)) d i) :=
  Single.DegreeIdealRelations.singleDegreeIdeal_relations_succ N (Homogeneous.IdealIncidence.homogeneousDegreeRelations I N) _
    (degreeGeneratedIdeal_span_relations I N) d hd

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.DegreeGeneratedRelations
