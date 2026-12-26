import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Negative.ProjectiveTwistingBundle
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ReciprocalFrameTensorIsomorphism
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ConstructedCompatibleFrames
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Tensor.LineBundles
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 张量逆 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ProjectiveTwisting.TensorInverse

noncomputable section

/-! 所构造的次数互为相反数的正、负射影扭转层在张量积下互逆。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {R : Type u} [CommRing R] {n : ℕ} (I : HomogeneousIdeal (HilbertScheme.Presentations.Hilbert.Polynomial.GradedHilbert.grading R n))

def projectiveTwisting_positive_negative_iso (d : ℕ) :
    ((Bundle.projectiveTwistingBundle I d).tensor (Negative.ProjectiveTwistingBundle.negativeProjectiveTwistingBundle I d)).sheaf ≅
      Line.Bundles.structureModule (Proj (HilbertScheme.Presentations.Graded.Quotient.GradedHilbert.quotientGrading I)) :=
  (ConstructedCompatibleFrames.openFrameSheafFrames (Bundle.projectiveTwistingTransitions I d)).reciprocalTensorIso
    (ConstructedCompatibleFrames.openFrameSheafFrames (Bundle.projectiveTwistingTransitions I d).reciprocal) (Bundle.projectiveTwistingCover I)

def projectiveTwisting_negative_positive_iso (d : ℕ) :
    ((Negative.ProjectiveTwistingBundle.negativeProjectiveTwistingBundle I d).tensor (Bundle.projectiveTwistingBundle I d)).sheaf ≅
      Line.Bundles.structureModule (Proj (HilbertScheme.Presentations.Graded.Quotient.GradedHilbert.quotientGrading I)) :=
  Tensor.ProductSheaf.tensorModuleCommIso _ _ ≪≫ projectiveTwisting_positive_negative_iso I d

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ProjectiveTwisting.TensorInverse
