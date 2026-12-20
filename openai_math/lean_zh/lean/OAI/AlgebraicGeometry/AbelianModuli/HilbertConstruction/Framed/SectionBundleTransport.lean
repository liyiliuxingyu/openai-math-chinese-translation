import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Family.FramedSectionEvaluation
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Coefficient.SectionBundleTransport
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Power.SectionTransitions
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 沿丛同构传送截面 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Framed.SectionBundleTransport

noncomputable section

/-! 沿同一个丛同构传送截面及其纤维标架，
保持该截面的实际取值不变。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X S : Scheme.{u}}

def transportedSectionFrame {L M : Line.Bundles.LineBundle X} (x : S ⟶ X) (h : L.sheaf ≅ M.sheaf)
    (e : (L.pullback x).sheaf ≅ Line.Bundles.structureModule S) :
    (M.pullback x).sheaf ≅ Line.Bundles.structureModule S :=
  (Scheme.Modules.pullback x).mapIso h.symm ≪≫ e

theorem familyFramedSectionValue_bundleIso {L M : Line.Bundles.LineBundle X}
    (x : S ⟶ X) (h : L.sheaf ≅ M.sheaf) (e : (L.pullback x).sheaf ≅ Line.Bundles.structureModule S)
    (a : Line.Bundles.structureModule X ⟶ L.sheaf) :
    Family.FramedSectionEvaluation.familyFramedSectionValue M x (transportedSectionFrame x h e) (a ≫ h.hom) =
      Family.FramedSectionEvaluation.familyFramedSectionValue L x e a := by
  unfold Family.FramedSectionEvaluation.familyFramedSectionValue
  rw [Power.SectionTransitions.pullbackSection_postcomp]
  congr 1
  change (Ample.LineBundles.pullbackSection x a ≫ ((Scheme.Modules.pullback x).mapIso h).hom) ≫
    (((Scheme.Modules.pullback x).mapIso h).inv ≫ e.hom) = _
  rw [Category.assoc, Iso.hom_inv_id_assoc]

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Framed.SectionBundleTransport
