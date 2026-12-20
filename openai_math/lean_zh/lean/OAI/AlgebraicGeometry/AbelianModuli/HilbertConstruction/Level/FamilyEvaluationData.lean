import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Level.GlobalSections
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Level.LabelEnumeration
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Graph.EmbeddingNumerics
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Polarized.GraphBundles
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Family.FramedEvaluationBaseChange
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 族的求值数据 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 实际的统一图像线丛、有序标记截面
以及它们在给定标架下的求值矩阵。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry
universe u
variable {S : Scheme.{u}} {g N n : ℕ} {δ : Fin g → ℕ} [NeZero n]
variable (A : PolarizationData.PolarizedAbelianWithFullLevel g δ N S)

abbrev PolarizationData.PolarizedAbelianWithFullLevel.uniformFrameLineBundle : Line.Bundles.LineBundle A.abelian.scheme.left :=
  A.graphBundle.tensorPower (Graph.EmbeddingNumerics.graphUniformEmbeddingDegree g δ)

def PolarizationData.PolarizedAbelianWithFullLevel.fullLevelSectionAtIndex (level : A.abelian.FullLevel n) (i : Fin (n ^ (2 * g))) :
    S ⟶ A.abelian.scheme.left :=
  A.abelian.fullLevelGlobalSection level (PolarizationData.PolarizedAbelianWithFullLevel.fullLevelLabelEnumeration (g := g) (n := n) i)

def PolarizationData.PolarizedAbelianWithFullLevel.fullLevelFamilyEvaluationMatrix (level : A.abelian.FullLevel n)
    (s : Fin (Graph.EmbeddingNumerics.graphUniformEmbeddingSectionRank g δ) →
      (Line.Bundles.structureModule A.abelian.scheme.left ⟶ A.uniformFrameLineBundle.sheaf))
    (e : ∀ i : Fin (n ^ (2 * g)),
      (A.uniformFrameLineBundle.pullback (A.fullLevelSectionAtIndex level i)).sheaf ≅ Line.Bundles.structureModule S) :
    Fin (n ^ (2 * g)) → Fin (Graph.EmbeddingNumerics.graphUniformEmbeddingSectionRank g δ) → Γ(S, ⊤) :=
  fun i k => Family.FramedSectionEvaluation.familyFramedSectionValue A.uniformFrameLineBundle (A.fullLevelSectionAtIndex level i) (e i) (s k)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
