import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.PushforwardZariskiComparison
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 无环条件下直像的上同调比较 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.AcyclicPushforwardCohomologyComparison

noncomputable section

/-! 若仿射开覆盖的逆像覆盖中各个交集都是无环的，则直像层的上同调与源空间上原层的上同调同构。 -/
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry _root_.TopologicalSpace
universe u

def pushforwardCohomologyAcyclicCoverEquiv
    {X Y : Scheme.{u}} [Y.IsSeparated] (f : X ⟶ Y)
    [QuasiCompact f] [IsSeparated f] (M : X.Modules) [M.IsQuasicoherent]
    {ι : Type u} [LinearOrder ι] (U : ι → Y.Opens)
    (hU : ⨆ i, U i = ⊤) (hUa : ∀ i, IsAffineOpen (U i))
    (hacyc : Cech.AcyclicIntersectionColumns.IntrinsicCech.CechIntersectionsAcyclic (fun i => f ⁻¹ᵁ U i)
      ((SheafOfModules.toSheaf X.ringCatSheaf).obj M)) (n : ℕ) :
    Zariski.Cohomology.ZariskiCohomology.H ((Scheme.Modules.pushforward f).obj M) (n + 1) ≃+
      Zariski.Cohomology.ZariskiCohomology.H M (n + 1) := by
  let W := (Scheme.Modules.pushforward f).obj M
  let V := fun i => f ⁻¹ᵁ U i
  have : W.IsQuasicoherent := Quasicoherent.Image.quasiCompact_separated_directImage_quasicoherent f M
  let c : Γ(Y, ⊤) →+* Γ(Y, ⊤) := RingHom.id _
  let eY := OrderedCech.ZariskiComparison.orderedCechZariskiModuleIso c W U hU hUa n
  let eP := HomologicalComplex.homologyMapIso
    (OrderedCech.PushforwardComplex.orderedCoefficientCechComplexPushforwardIso f c M U) (n + 1)
  let eO := Ordered.CoefficientCechHomotopyEquivalence.coefficientCechOrderedHomologyIso (f.appTop.hom.comp c) M V (n + 1)
  let eN := CoefficientCech.HomologyForget.coefficientCechComplexHomologyForgetIso (f.appTop.hom.comp c) M V (n + 1)
  let eH := IntrinsicCech.SheafCohomologyComparison.cechHomologySuccIsoOfAcyclicIntersections V
    ((SheafOfModules.toSheaf X.ringCatSheaf).obj M)
    (Affine.PushforwardZariskiComparison.inverseImageOpens_iSup_eq_top f U hU) hacyc n
  exact eY.toLinearEquiv.toAddEquiv.symm.trans (eP.symm.toLinearEquiv.toAddEquiv.trans
    (eO.symm.toLinearEquiv.toAddEquiv.trans
      (eN.addCommGroupIsoToAddEquiv.trans eH.addCommGroupIsoToAddEquiv)))

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.AcyclicPushforwardCohomologyComparison
