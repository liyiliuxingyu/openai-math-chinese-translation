import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.GeometricSections
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 拟凝聚模的拉回 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.QuasicoherentPullback

noncomputable section

/-! 沿仿射概形之间的态射对拟凝聚模作实际拉回，所得仍为拟凝聚模。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme.Modules
universe u

theorem affine_pullback_quasicoherent {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
    (f : X ⟶ Y) (M : Y.Modules) [M.IsQuasicoherent] :
    ((pullback f).obj M).IsQuasicoherent := by
  let e : (pullback f).obj M ≅ (SectionAdjunction.AffineSectionAdjunction.left X).obj
      ((ModuleCat.extendScalars f.appTop.hom).obj ((SectionAdjunction.AffineSectionAdjunction.sections Y).obj M)) :=
    (pullback f).mapIso (SectionCounit.AffineSectionAdjunction.counitIso Y M).symm ≪≫
      (GeometricSections.AffineGeometricSections.leftComparison f).app _
  exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso e.symm
    (SectionAdjunction.AffineSectionAdjunction.left_quasicoherent X _)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.QuasicoherentPullback
