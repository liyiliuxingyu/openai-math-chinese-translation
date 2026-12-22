import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Polynomial.Reindex
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.MapOverBase
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.ProjectivePresentations
import OAI.AlgebraicGeometry.HilbertScheme.Presentations.Relative.GrassmannianProjectivity
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 空间的重新编号 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.SpaceReindex

noncomputable section

/-!
比较用有限坐标集定义的射影空间与 HilbertConstruction 中以有限序数为指标的射影空间，
并说明这种比较与任意基底的相容性。
-/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable (R : Type u) [CommRing R] {σ : Type u} {n : ℕ}

theorem degreeZeroConstants_eq_algebraMap :
    (ProjectivePresentations.degreeZeroConstants R n).toRingHom = algebraMap R (ProjectivePresentations.coordinateGrading R n 0) := by
  apply RingHom.ext
  intro r
  rfl

def affineProjectiveSpaceReindexIso (e : σ ≃ Fin (n + 1)) :
    Over.mk (HilbertScheme.Presentations.Projective.Flatness.GradedHilbert.projectiveStructureMap (HilbertScheme.Presentations.Polynomial.Dehomogenization.PolynomialProjective.polynomialGrading σ R)) ≅
      ProjectivePresentations.affineProjectiveSpace R n :=
  Over.isoMk (Polynomial.Reindex.polynomialProjectiveReindexIso R e) (by
    change (Polynomial.Reindex.polynomialProjectiveReindexIso R e).hom ≫
      (Proj.toSpecZero (ProjectivePresentations.coordinateGrading R n) ≫
        Spec.map (CommRingCat.ofHom (ProjectivePresentations.degreeZeroConstants R n).toRingHom)) = _
    rw [degreeZeroConstants_eq_algebraMap]
    exact MapOverBase.projectiveMap_over_base _ _ (Polynomial.Reindex.polynomialReindexGraded R e.symm)
      (Polynomial.Reindex.polynomialReindexGraded_irrelevant R e.symm) (by
        intro r
        exact MvPolynomial.rename_C e.symm r))

/-- 在任意给定的同一基底上，重新编号给出相对射影空间之间的同构。 -/
def relativeProjectiveSpaceReindexIso (S : Scheme.{u}) (e : σ ≃ Fin (n + 1)) :
    Over.mk (HilbertScheme.Presentations.Relative.GrassmannianProjectivity.PolynomialProjective.relativeProjectiveSpaceProjection σ S) ≅ ProjectivePresentations.projectiveSpaceOver S n :=
  (Over.pullback S.toSpecΓ).mapIso (affineProjectiveSpaceReindexIso Γ(S, ⊤) e)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.SpaceReindex
