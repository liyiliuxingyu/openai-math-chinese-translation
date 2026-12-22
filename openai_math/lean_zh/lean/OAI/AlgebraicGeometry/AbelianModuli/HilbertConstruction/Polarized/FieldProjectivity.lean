import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Field.GeometricAmpleness
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.CanonicalGraph.Ampleness
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 域上的射影性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 任意域上的每个带满水平结构的极化阿贝尔对象都有丰沛的典范图像丛及实际的射影表示。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {K : Type u} [Field K] {g N : ℕ} {δ : Fin g → ℕ}
variable (A : PolarizationData.PolarizedAbelianWithFullLevel g δ N (Spec (.of K)))

theorem PolarizationData.PolarizedAbelianWithFullLevel.graphBundle_isAmple_overField : A.graphBundle.IsAmple :=
  A.graphBundle.isAmple_of_geometric_fibers_overField A.abelian.scheme.hom
    A.graphBundle_ample_geometricFiber

def PolarizationData.PolarizedAbelianWithFullLevel.projectivePresentation_overField : Projective.ProjectivePresentations.ProjectivePresentation A.abelian.scheme :=
  A.graphBundle_isAmple_overField.projectivePresentation A.abelian.scheme.hom

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
