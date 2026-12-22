import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.PointwiseGeometricProjectivity
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.CanonicalGraph.Ampleness
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 逐点射影性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 在仿射基底上，典范极化丛丰沛当且仅当逐点都有它的正次幂的整体截面在该点不消失。这些截面给出一个实际的射影表示。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {S : Scheme.{u}} [IsAffine S] {g N : ℕ} {δ : Fin g → ℕ}
variable (A : PolarizationData.PolarizedAbelianWithFullLevel g δ N S)

theorem PolarizationData.PolarizedAbelianWithFullLevel.graphBundle_isAmple_iff_pointwise_power_sections :
    A.graphBundle.IsAmple ↔
      ∀ x : A.abelian.scheme.left, ∃ (n : ℕ) (_ : 0 < n)
        (s : Line.Bundles.structureModule A.abelian.scheme.left ⟶ (A.graphBundle.tensorPower n).sheaf),
        x ∈ Ample.LineBundles.sectionNonvanishing s := by
  constructor
  · intro h x
    obtain ⟨n, hn, s, hx, _⟩ := (A.graphBundle.isAmple_iff_tensorPower.mp h).2 x
    exact ⟨n, hn, s, hx⟩
  · intro h
    exact A.graphBundle.isAmple_of_geometric_fibers_of_pointwise_sections A.abelian.scheme.hom
      (A.graphBundle_ample_geometricFiber) h

def PolarizationData.PolarizedAbelianWithFullLevel.projectivePresentation_of_pointwise_graph_sections
    (h : ∀ x : A.abelian.scheme.left, ∃ (n : ℕ) (_ : 0 < n)
      (s : Line.Bundles.structureModule A.abelian.scheme.left ⟶ (A.graphBundle.tensorPower n).sheaf),
      x ∈ Ample.LineBundles.sectionNonvanishing s) : Projective.ProjectivePresentations.ProjectivePresentation A.abelian.scheme :=
  ((A.graphBundle_isAmple_iff_pointwise_power_sections).mpr h).projectivePresentation A.abelian.scheme.hom

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
