import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ProjectiveTwisting.CoefficientChange
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.RelativeProjective.TwistingBundle
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.AffineProjective.Charts
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 扭转丛的仿射拉回 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Relative.TwistingAffinePullback

noncomputable section

/-! 在每个实际的仿射基图上，相对射影扭转丛成为该图的系数环上的标准射影 O(1) 丛。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {S : Scheme.{u}} {R : CommRingCat.{u}} (x : Spec R ⟶ S) (n : ℕ)

def relativeProjectiveTwistingBundle_affineIso :
    ((RelativeProjective.TwistingBundle.relativeProjectiveTwistingBundle S n).pullback (AffineProjective.Charts.affineProjectiveChartMap x n)).sheaf ≅
      (Section.AbsoluteTwistingBundle.affineProjectiveTwistingBundle R n).sheaf := by
  let L := Section.AbsoluteTwistingBundle.affineProjectiveTwistingBundle Γ(S, ⊤) n
  let p := Limits.pullback.fst (Projective.ProjectivePresentations.affineProjectiveSpace Γ(S, ⊤) n).hom S.toSpecΓ
  exact (Scheme.Modules.pullbackComp (AffineProjective.Charts.affineProjectiveChartMap x n) p).app L.sheaf ≪≫
    (Scheme.Modules.pullbackCongr (AffineProjective.Charts.affineProjectiveChartMap_fst x n)).app L.sheaf ≪≫
      ProjectiveTwisting.CoefficientChange.affineProjectiveTwistingBundle_coefficientIso (AffineProjective.Charts.affinePointCoefficients x) n

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Relative.TwistingAffinePullback
