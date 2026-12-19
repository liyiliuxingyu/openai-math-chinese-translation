import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Closed.DiagramAmbientIso
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.DiagramPullbackProjection
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.EquifiberedOverDiagrams
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 环境空间的有向粘合 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Closed

noncomputable section

/-! 还原所得的闭模型的目标继承了实际环境坐标图的局部有向粘合结构。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u v

theorem AlgebraDiagramModel.ClosedAlgebraDiagramModel.targetDiagram_locallyDirected
    {C R : Type u} [CommRing C] [CommRing R] [Algebra C R]
    {J : Type v} [Category J] [Quiver.IsThin J]
    (G : J ⥤ Over (Spec (.of C))) [∀ i, IsAffine (G.obj i).left]
    [∀ {i j} (h : i ⟶ j), IsOpenImmersion (G.map h).left]
    [((G ⋙ Over.forget (Spec (.of C))) ⋙ Scheme.forget).IsLocallyDirected]
    {B : Jᵒᵖ ⥤ CommAlgCat.{u} C}
    (M : AlgebraDiagramModel.ClosedAlgebraDiagramModel (R := R) (Affine.CoordinateFunctor.affineCoordinateFunctor C G) B) :
    ((M.targetDiagram ⋙ Over.forget (Spec (.of M.closingCoefficients))) ⋙ Scheme.forget).IsLocallyDirected := by
  let c := Spec.map (CommRingCat.ofHom (algebraMap C M.coefficients))
  let d := Spec.map (CommRingCat.ofHom (algebraMap M.coefficients M.closingCoefficients))
  have {i j : J} (h : i ⟶ j) : IsOpenImmersion ((G ⋙ Over.pullback c).map h).left :=
    Affine.FunctorBaseChange.affineFunctorBaseChange_open G c h
  have : (((G ⋙ Over.pullback c) ⋙ Over.forget (Spec (.of M.coefficients))) ⋙ Scheme.forget).IsLocallyDirected :=
    DiagramPullbackProjection.diagramPullback_locallyDirected G c
  have {i j : J} (h : i ⟶ j) : IsOpenImmersion (((G ⋙ Over.pullback c) ⋙ Over.pullback d).map h).left :=
    Affine.FunctorBaseChange.affineFunctorBaseChange_open (G ⋙ Over.pullback c) d h
  have : ((((G ⋙ Over.pullback c) ⋙ Over.pullback d) ⋙ Over.forget (Spec (.of M.closingCoefficients))) ⋙
      Scheme.forget).IsLocallyDirected := DiagramPullbackProjection.diagramPullback_locallyDirected (G ⋙ Over.pullback c) d
  let e := M.targetBaseChangeIso G
  exact EquifiberedOverDiagrams.equifiberedOverDiagram_locallyDirected e.hom (NatTrans.Equifibered.of_isIso e.hom)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Closed
