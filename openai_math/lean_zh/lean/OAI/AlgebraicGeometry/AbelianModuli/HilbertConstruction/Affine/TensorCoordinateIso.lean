import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.TensorDiagramIso
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 张量坐标同构 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.TensorCoordinateIso

noncomputable section

/-! 基变换后的仿射图表之间的同构给出相应张量坐标代数之间的相容同构。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u v w

variable {C R : Type u} [CommRing C] [CommRing R] [Algebra C R]
variable {J : Type v} [Category.{w} J] (F G : J ⥤ Over (Spec (.of C)))
variable [∀ i, IsAffine (F.obj i).left] [∀ i, IsAffine (G.obj i).left]
variable (e : F ⋙ Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap C R))) ≅
  G ⋙ Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap C R))))

def affineTensorCoordinateOppositeIso :
    (CoordinateFunctor.affineCoordinateFunctor C F ⋙ AlgebraTensorFunctor.algebraTensorFunctor C R).rightOp ≅
    (CoordinateFunctor.affineCoordinateFunctor C G ⋙ AlgebraTensorFunctor.algebraTensorFunctor C R).rightOp := by
  letI := (algSpec.fullyFaithful (R := CommRingCat.of R)).full
  letI := (algSpec.fullyFaithful (R := CommRingCat.of R)).faithful
  exact Functor.fullyFaithfulCancelRight (algSpec (.of R))
    (TensorDiagramIso.affineTensorDiagramIso C R F ≪≫ e ≪≫ (TensorDiagramIso.affineTensorDiagramIso C R G).symm)

def affineTensorCoordinateMap :
    CoordinateFunctor.affineCoordinateFunctor C G ⋙ AlgebraTensorFunctor.algebraTensorFunctor C R ⟶
    CoordinateFunctor.affineCoordinateFunctor C F ⋙ AlgebraTensorFunctor.algebraTensorFunctor C R :=
  (affineTensorCoordinateOppositeIso F G e).hom.removeRightOp

theorem affineTensorCoordinateMap_bijective (i : Jᵒᵖ) :
    Function.Bijective ((affineTensorCoordinateMap F G e).app i).hom :=
  (CommAlgCat.algEquivOfIso ((affineTensorCoordinateOppositeIso F G e).app i.unop).unop).bijective

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.TensorCoordinateIso
