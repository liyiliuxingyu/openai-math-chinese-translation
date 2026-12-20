import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LineBundle.FramePresentation
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ReciprocalPairingNondegeneracy
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 截面配对 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 所构造的逆线丛给出一个非退化配对，可用来检出原线丛的实际整体截面。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {X : Scheme.{u}} (L : Line.Bundles.LineBundle X)

def Line.Bundles.LineBundle.sectionPairing : Bilinear.Sheaves.SheafBilinearMap L.sheaf L.reciprocalFrameBundle.sheaf (Line.Bundles.structureModule X) :=
  L.naturalFrames.compatible.reciprocalPairing
    (ConstructedCompatibleFrames.openFrameSheafFrames L.naturalFrames.transitions.reciprocal) L.frameOpen_covers

theorem Line.Bundles.LineBundle.sectionPairing_contractLeft_injective : Function.Injective L.sectionPairing.contractLeft :=
  L.naturalFrames.compatible.reciprocalPairing_contractLeft_injective
    (ConstructedCompatibleFrames.openFrameSheafFrames L.naturalFrames.transitions.reciprocal) L.frameOpen_covers

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
