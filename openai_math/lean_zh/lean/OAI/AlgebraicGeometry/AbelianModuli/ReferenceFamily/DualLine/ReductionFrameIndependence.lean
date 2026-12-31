import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.DualLine.IsoInvariance
import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.SplitFrameReduction
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 与约化标架的选取无关 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.DualLine.ReductionFrameIndependence

noncomputable section

/-! 代数形变类与所选的整体约化标架无关，
并且在任意实际的线层同构下不变。 -/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
open _root_.CategoryTheory.MonoidalCategory

variable (X : Over Foundations.Scheme.ProjectiveSpace.complexBase) [LocallyOfFiniteType X.hom] [IsReduced X.left]
    [IsAffineHom (pullback.diagonal (terminal.from (LieRanks.dualNumberTest ℂ ⊗ X).left))]

theorem dualLineDeformationClass_frame_independent
    (L : HilbertConstruction.Line.Bundles.LineBundle (LieRanks.dualNumberTest ℂ ⊗ X).left)
    (e d : (Scheme.Modules.pullback (RepresentationTheory.Theta.Geometric.Dual.BaseChangeReduction.dualBaseChangeReduction X).left).obj L.sheaf ≅ ArithmeticGeometry.OrdinaryLocus.Openness.LineBundle.Construction.structureSheafModule X.left) :
    DeformationClass.dualLineDeformationClass X L d = DeformationClass.dualLineDeformationClass X L e := by
  let p := (CategoryTheory.CartesianMonoidalCategory.snd (LieRanks.dualNumberTest ℂ) X).left
  let q := SplitFrameReduction.splitReductionFrameAut (RepresentationTheory.Theta.Geometric.Dual.BaseChangeReduction.dualBaseChangeReduction X).left p e d
  have h := SplitFrameReduction.splitReductionFrameAut_reduces (RepresentationTheory.Theta.Geometric.Dual.BaseChangeReduction.dualBaseChangeReduction X).left p
    (congrArg (fun f : X ⟶ X => f.left) (Dual.ReductionOpens.dualBaseChangeReduction_projection X)) e d
  exact (congrArg (DeformationClass.dualLineDeformationClass X L) h).symm.trans (IsoInvariance.dualLineDeformationClass_iso X L L e q)

theorem dualLineDeformationClass_of_iso
    (L K : HilbertConstruction.Line.Bundles.LineBundle (LieRanks.dualNumberTest ℂ ⊗ X).left)
    (e : (Scheme.Modules.pullback (RepresentationTheory.Theta.Geometric.Dual.BaseChangeReduction.dualBaseChangeReduction X).left).obj L.sheaf ≅ ArithmeticGeometry.OrdinaryLocus.Openness.LineBundle.Construction.structureSheafModule X.left)
    (d : (Scheme.Modules.pullback (RepresentationTheory.Theta.Geometric.Dual.BaseChangeReduction.dualBaseChangeReduction X).left).obj K.sheaf ≅ ArithmeticGeometry.OrdinaryLocus.Openness.LineBundle.Construction.structureSheafModule X.left)
    (q : K.sheaf ≅ L.sheaf) : DeformationClass.dualLineDeformationClass X K d = DeformationClass.dualLineDeformationClass X L e :=
  (dualLineDeformationClass_frame_independent X K
    ((Scheme.Modules.pullback (RepresentationTheory.Theta.Geometric.Dual.BaseChangeReduction.dualBaseChangeReduction X).left).mapIso q ≪≫ e) d).trans
      (IsoInvariance.dualLineDeformationClass_iso X L K e q)

end

end OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.DualLine.ReductionFrameIndependence
