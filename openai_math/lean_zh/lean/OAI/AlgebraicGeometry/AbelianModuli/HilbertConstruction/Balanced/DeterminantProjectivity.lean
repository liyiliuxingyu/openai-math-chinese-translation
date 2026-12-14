import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Balanced.VeroneseProjectivePresentation
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Veronese.ProjectiveBaseCompatibility
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 行列式构造的射影性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Balanced.DeterminantProjectivity

noncomputable section

/-! 实际构造的平衡行列式代数的射影谱在
其系数环上具有射影表示。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped Classical
universe u

def transportProjectivePresentation {S : Scheme.{u}} {X Y : Over S}
    (e : X ≅ Y) (P : Projective.ProjectivePresentations.ProjectivePresentation Y) : Projective.ProjectivePresentations.ProjectivePresentation X where
  dimension := P.dimension
  embedding := e.hom ≫ P.embedding
  closedImmersion := by
    change IsClosedImmersion (e.hom.left ≫ P.embedding.left)
    let : IsIso e.hom.left := (Over.forget S).map_isIso e.hom
    let : IsClosedImmersion P.embedding.left := P.closedImmersion
    infer_instance

theorem balancedDeterminant_projective_presentation
    (R : Type u) [CommRing R] {r m : ℕ} (hr : 0 < r) (i : Fin m) :
    Nonempty (Projective.ProjectivePresentations.ProjectivePresentation (Over.mk (HilbertScheme.Presentations.Projective.Flatness.GradedHilbert.projectiveStructureMap (DeterminantGrading.balancedDeterminantGrading R r m i)))) := by
  obtain ⟨N, ⟨P⟩⟩ := VeroneseProjectivePresentation.balancedDeterminant_veronese_projective_presentation R hr i
  exact ⟨transportProjectivePresentation
    (Veronese.ProjectiveBaseCompatibility.veroneseProjectiveOverIso (DeterminantGrading.balancedDeterminantGrading R r m i) (N : ℕ)) P⟩

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Balanced.DeterminantProjectivity
