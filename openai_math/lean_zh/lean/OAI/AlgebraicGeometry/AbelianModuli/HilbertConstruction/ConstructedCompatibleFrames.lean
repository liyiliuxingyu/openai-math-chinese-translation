import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.CompatibleSheaf
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.OpenFrame.GeneratorChanges
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.OpenFrame.ModuleSheaf
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 所构造的相容标架 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ConstructedCompatibleFrames

noncomputable section

/-! 粘合所得的标架层具有实际的相容局部标架，实现了用来定义它的余循环。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {X : Scheme.{u}} {ι : Type u} {U : ι → X.Opens} (D : OpenFrame.Transitions.OpenFrameTransitions U)

def openFrameSheafFrames : CompatibleSheaf.CompatibleSheafFrames D (OpenFrame.ModuleSheaf.openFrameModuleSheaf D) where
  frame V i hi := OpenFrame.LocalFreeness.openFrameLocalEquiv D V i hi
  restrict V W h i hi x := OpenFrame.GeneratorNaturality.openFrameGenerator_restriction D (V := V) (W := W) h i hi x
  change V i j hi hj x := OpenFrame.GeneratorChanges.openFrameGenerator_change D V i j hi hj x

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ConstructedCompatibleFrames
