import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ProjectiveTwisting.CoefficientChange
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.RelativeProjective.TwistingBundle
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.RelativeProjective.BaseMaps
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 扭转丛的换基 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.RelativeProjective.TwistingBaseChange

noncomputable section

/-! 通过实际的相对射影基映射，相对射影扭转丛与任意概形换基交换。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
universe u

def relativeProjectiveTwistingBundle_baseChangeIso
    {S T : Scheme.{u}} (f : T ⟶ S) (n : ℕ) :
    ((TwistingBundle.relativeProjectiveTwistingBundle S n).pullback (BaseMaps.relativeProjectiveBaseMap f n)).sheaf ≅
      (TwistingBundle.relativeProjectiveTwistingBundle T n).sheaf := by
  let L := Section.AbsoluteTwistingBundle.affineProjectiveTwistingBundle Γ(S, ⊤) n
  exact (Scheme.Modules.pullbackComp (BaseMaps.relativeProjectiveBaseMap f n)
      (BaseMaps.relativeProjectiveCoefficientProjection S n)).app L.sheaf ≪≫
    (Scheme.Modules.pullbackCongr (BaseMaps.relativeProjectiveBaseMap_fst f n)).app L.sheaf ≪≫
    (Scheme.Modules.pullbackComp (BaseMaps.relativeProjectiveCoefficientProjection T n)
      (Projective.CoefficientFunctoriality.polynomialProjectiveMap f.appTop n)).symm.app L.sheaf ≪≫
    (Scheme.Modules.pullback (BaseMaps.relativeProjectiveCoefficientProjection T n)).mapIso
      (ProjectiveTwisting.CoefficientChange.affineProjectiveTwistingBundle_coefficientIso f.appTop n)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.RelativeProjective.TwistingBaseChange
