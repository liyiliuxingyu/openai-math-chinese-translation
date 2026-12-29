import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Truncated.ProjectiveFamily
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Truncated.QuotientBaseChange
import OAI.AlgebraicGeometry.HilbertScheme.Presentations.Projective.BaseChange
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 族的基变换 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Truncated

noncomputable section

/-! 由有限商数据生成射影族的构造与任意系数变换可交换。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry
open OAI.AlgebraicGeometry.HilbertScheme.Presentations.Projective.BaseChange.GradedHilbert

universe u

variable {R : Type u} [CommRing R] {n B : ℕ} {r : ℕ → ℕ}
variable (D : GradedClassification.TruncatedGradedQuotientData R (Fin (n + 1)) B r)
variable (A : Type u) [CommRing A] [Algebra R A]

def GradedClassification.TruncatedGradedQuotientData.projectiveFamilyExtensionIso : (D.baseChange A).projectiveFamily ≅
    Over.mk (HilbertScheme.Presentations.Projective.Flatness.GradedHilbert.projectiveStructureMap (HilbertScheme.Presentations.Graded.Quotient.GradedHilbert.quotientGrading
      (HilbertScheme.Presentations.Graded.BaseChange.GradedHilbert.extendedHomogeneousIdeal (S := A) D.generatedIdeal))) :=
  eqToIso (congrArg (fun I : HomogeneousIdeal (HilbertScheme.Presentations.Hilbert.Polynomial.GradedHilbert.grading A n) =>
    Over.mk (HilbertScheme.Presentations.Projective.Flatness.GradedHilbert.projectiveStructureMap (HilbertScheme.Presentations.Graded.Quotient.GradedHilbert.quotientGrading I))) (D.baseChange_generatedIdeal A))

def GradedClassification.TruncatedGradedQuotientData.projectiveFamilyBaseChangeIso :
    (D.baseChange A).projectiveFamily ≅
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R A)))).obj D.projectiveFamily :=
  D.projectiveFamilyExtensionIso A ≪≫
    Over.isoMk (HilbertScheme.Presentations.Projective.BaseChange.GradedHilbert.projectiveQuotientBaseChangeIso (S := A) D.generatedIdeal)
      ((HilbertScheme.Presentations.Projective.BaseChange.GradedHilbert.projectiveQuotient_isPullback (S := A) D.generatedIdeal).isoPullback_hom_snd)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Truncated
