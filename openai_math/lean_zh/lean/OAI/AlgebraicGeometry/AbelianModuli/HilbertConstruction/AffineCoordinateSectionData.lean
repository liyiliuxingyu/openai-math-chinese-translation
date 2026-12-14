import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.CoordinateSectionData
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 仿射坐标截面数据 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.AffineCoordinateSectionData

noncomputable section

/-! 在坐标数据中，保留确定系数谱的环及其所带的结构。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
universe u
abbrev bundledAffineProjectiveSpace (R : CommRingCat.{u}) (n : ℕ) : Over (Spec R) :=
  Projective.ProjectivePresentations.affineProjectiveSpace R n
abbrev bundledAffineCoordinatePresentation (R : CommRingCat.{u}) (n : ℕ) :
    Projective.ProjectivePresentations.ProjectivePresentation (S := Spec R) (bundledAffineProjectiveSpace R n) :=
  Projective.PresentationBaseChange.nativeAffineProjectivePresentation R n

def bundledAffineCoordinateSectionData (R : CommRingCat.{u}) (n : ℕ) :
    (bundledAffineCoordinatePresentation R n).SectionData (Section.AbsoluteTwistingBundle.affineProjectiveTwistingBundle R n) := by
  cases R with
  | of R => exact Affine.CoordinateSectionData.affineCoordinateSectionData R n

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.AffineCoordinateSectionData
