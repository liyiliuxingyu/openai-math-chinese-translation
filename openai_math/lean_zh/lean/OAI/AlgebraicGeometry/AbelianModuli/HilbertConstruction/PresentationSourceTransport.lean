import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Canonical.ProjectiveSections
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.IsoCoefficientSectionBasis
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 表示的源概形的转移 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 完备的表示截面数据可沿基底上的同构拉回，
并保留实际的系数基及截面。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {S : Scheme.{u}} {X Y : Over S} {P : Projective.ProjectivePresentations.ProjectivePresentation Y}
variable {L : Line.Bundles.LineBundle Y.left} {D : P.SectionData L}

local instance Projective.ProjectivePresentations.ProjectivePresentation.SectionData.sourceTransportClosedImmersion (e : X ≅ Y) : IsClosedImmersion e.hom.left :=
  Grassmann.ProjectivePresentation.overIso_closedImmersion e

def Projective.ProjectivePresentations.ProjectivePresentation.SectionData.CompleteData.precompIso (C : D.CompleteData) (e : X ≅ Y) :
    (D.precomp e.hom).CompleteData where
  basis := C.basis.map (IsoCoefficientSectionBasis.sourceIsoCoefficientSectionEquiv e L.sheaf)
  sections_eq := by
    funext i
    change Ample.LineBundles.pullbackSection e.hom.left (D.sections i) = _
    exact (congrArg (Ample.LineBundles.pullbackSection e.hom.left) (congrFun C.sections_eq i)).trans
      (IsoCoefficientSectionBasis.coefficientRingBasisFamily_sourceIso e L.sheaf C.basis i).symm

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
