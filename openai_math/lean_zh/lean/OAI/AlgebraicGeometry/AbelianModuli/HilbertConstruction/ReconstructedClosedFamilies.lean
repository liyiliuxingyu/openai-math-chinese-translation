import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ReconstructedProjectiveFamilies
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Closed.Families
import Mathlib.AlgebraicGeometry.Noetherian
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 重构的闭族 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-!
在诺特系数环上，重构的固有平坦射影概形给出
一个实际的 HilbertConstruction 平坦有限表现闭族。其典范的
理想层模型同构于所重构的射影商。
-/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {R σ : Type u} [CommRing R] [IsNoetherianRing R] [Finite σ]
attribute [local instance] MvPolynomial.gradedAlgebra
variable (D : GradedIdealReconstruction.GradedIdealRelations R σ)
variable (h : ∀ d, Module.Flat R (MvPolynomial.homogeneousSubmodule σ R d ⧸ D.piece d))

instance GradedIdealReconstruction.GradedIdealRelations.projectiveFamily_locallyFinitePresentation : LocallyOfFinitePresentation D.projectiveFamily.hom :=
  LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance

def GradedIdealReconstruction.GradedIdealRelations.flatClosedFamily : Closed.Families.FlatClosedFamily
    (Over.mk (HilbertScheme.Presentations.Projective.Flatness.GradedHilbert.projectiveStructureMap (MvPolynomial.homogeneousSubmodule σ R))) := by
  have : Flat D.projectiveFamily.hom := D.projectiveFamily_flat h
  exact Closed.Families.FlatClosedFamily.ofEmbedding D.projectiveFamilyEmbedding

def GradedIdealReconstruction.GradedIdealRelations.flatClosedFamilyIso : D.projectiveFamily ≅ (D.flatClosedFamily h).scheme := by
  have : Flat D.projectiveFamily.hom := D.projectiveFamily_flat h
  exact Closed.Families.FlatClosedFamily.ofEmbeddingIso D.projectiveFamilyEmbedding

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
