import Mathlib.AlgebraicGeometry.Morphisms.Smooth
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 源概形开集的判据 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Smooth.OpenSourceCriterion

noncomputable section

/-! 包含在源概形光滑点集中的开子概形在基底上光滑。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

theorem smooth_open_source_of_le_smoothLocus
    {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFinitePresentation f]
    (U : X.Opens) (hU : U ≤ f.smoothLocus) : Smooth (U.ι ≫ f) := by
  apply Scheme.Hom.smoothLocus_eq_top_iff.mp
  rw [← Scheme.Hom.preimage_smoothLocus_eq]
  apply top_le_iff.mp
  intro x _
  exact hU x.property

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Smooth.OpenSourceCriterion
