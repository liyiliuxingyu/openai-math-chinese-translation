import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ReindexedSegreEvaluation
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.SegreOver
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 标准分次映射 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Segre.StandardGradedMap

noncomputable section

/-! 先作 Segre 嵌入，再对有限个坐标重新编号，
所得复合是一个显式的分次射影态射。各变量的像
就是商环中的矩阵元素。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.MvPolynomial
universe u
variable (R : Type u) [CommRing R] {n m d : ℕ}
variable (e : ChartProjections.SegreProjectiveIndex.{u} n m ≃ Fin (d + 1))

def segreStandardGradedMap : Projective.ProjectivePresentations.coordinateGrading R d →+*ᵍ ChartCoordinates.segreQuotientGrading (σ := ULift.{u} (Fin (n + 1)))
    (τ := ULift.{u} (Fin (m + 1))) R :=
  (HilbertScheme.Presentations.Homogeneous.Quotient.HomogeneousQuotient.gradedQuotientMap (HomogeneousRelations.segreHomogeneousIdeal R)).comp (Polynomial.Reindex.polynomialReindexGraded R e.symm)

theorem segreStandardGradedMap_variable (i : Fin (d + 1)) :
    segreStandardGradedMap R e (X i) = (ChartCoordinates.segreVariable R (e.symm i)).val := by
  change HilbertScheme.Presentations.Homogeneous.Quotient.HomogeneousQuotient.gradedQuotientMap (HomogeneousRelations.segreHomogeneousIdeal R) (MvPolynomial.rename e.symm (X i)) =
    HilbertScheme.Presentations.Homogeneous.Quotient.HomogeneousQuotient.gradedQuotientMap (HomogeneousRelations.segreHomogeneousIdeal R) (X (e.symm i))
  exact congrArg (HilbertScheme.Presentations.Homogeneous.Quotient.HomogeneousQuotient.gradedQuotientMap (HomogeneousRelations.segreHomogeneousIdeal R)) (MvPolynomial.rename_X e.symm i)

theorem segreStandardGradedMap_irrelevant :
    HomogeneousIdeal.irrelevant (ChartCoordinates.segreQuotientGrading (σ := ULift.{u} (Fin (n + 1)))
      (τ := ULift.{u} (Fin (m + 1))) R) ≤
    (HomogeneousIdeal.irrelevant (Projective.ProjectivePresentations.coordinateGrading R d)).map (segreStandardGradedMap R e) :=
  HomogeneousIdeal.irrelevant_le_map_comp
    (Polynomial.Reindex.polynomialReindexGraded_irrelevant R e.symm) (HilbertScheme.Presentations.Homogeneous.Quotient.HomogeneousQuotient.irrelevant_quotient_le_map (HomogeneousRelations.segreHomogeneousIdeal R))

theorem segreStandardGradedMap_proj :
    Proj.map (segreStandardGradedMap R e) (segreStandardGradedMap_irrelevant R e) =
      ProjectiveScheme.segreProjectiveInclusion (CommRingCat.of R) ≫ (Projective.SpaceReindex.affineProjectiveSpaceReindexIso R e).hom.left := by
  change Proj.map ((HilbertScheme.Presentations.Homogeneous.Quotient.HomogeneousQuotient.gradedQuotientMap (HomogeneousRelations.segreHomogeneousIdeal R)).comp
      (Polynomial.Reindex.polynomialReindexGraded R e.symm)) _ =
    Proj.map (HilbertScheme.Presentations.Homogeneous.Quotient.HomogeneousQuotient.gradedQuotientMap (HomogeneousRelations.segreHomogeneousIdeal R)) _ ≫
      Proj.map (Polynomial.Reindex.polynomialReindexGraded R e.symm) _
  exact Proj.map_comp _ _ _ _

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Segre.StandardGradedMap
