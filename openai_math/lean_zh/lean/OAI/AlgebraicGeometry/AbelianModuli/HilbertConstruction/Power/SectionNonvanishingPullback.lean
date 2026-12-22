import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LineBundle.PowerBaseChange
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LineBundle.NonvanishingBaseChange
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 截面非消失性的拉回 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Power.SectionNonvanishingPullback

noncomputable section

/-! 线丛的幂的截面拉回后是相应幂的截面，其非消失开集恰为原非消失开集的逆像。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (L : Line.Bundles.LineBundle Y) (n : ℕ)

def pullbackPowerSection (s : Line.Bundles.structureModule Y ⟶ (L.tensorPower n).sheaf) :
    Line.Bundles.structureModule X ⟶ ((L.pullback f).tensorPower n).sheaf :=
  Ample.LineBundles.pullbackSection f s ≫ (Line.Bundles.LineBundle.powerBaseChangeIso f L n).hom

theorem pullbackPowerSection_nonvanishing (s : Line.Bundles.structureModule Y ⟶ (L.tensorPower n).sheaf) :
    Ample.LineBundles.sectionNonvanishing (pullbackPowerSection f L n s) = f ⁻¹ᵁ Ample.LineBundles.sectionNonvanishing s :=
  (Ample.Powers.sectionNonvanishing_comp_iso _ (Line.Bundles.LineBundle.powerBaseChangeIso f L n)).trans
    (LineBundle.NonvanishingBaseChange.sectionNonvanishing_lineBundle_baseChange f (L.tensorPower n) s)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Power.SectionNonvanishingPullback
