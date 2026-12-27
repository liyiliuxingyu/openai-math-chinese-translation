import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Segre.TensorCoordinates
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.SpaceReindex
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 重新编号后的塞格雷求值 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ReindexedSegreEvaluation

noncomputable section

/-! 用一个有限序数对矩阵坐标重新编号后，塞格雷坐标图上的
求值就等于对行坐标与列坐标的乘积作标准射影坐标图上的
求值。 -/
open _root_.MvPolynomial
universe u
variable (R : Type u) [CommRing R] {n m d : ℕ}
variable (e : Segre.ChartProjections.SegreProjectiveIndex.{u} n m ≃ Fin (d + 1)) (p : Segre.ChartProjections.SegreProjectiveIndex.{u} n m)

def segreReindexedChartCoordinates (i : Fin (d + 1)) : Segre.ProjectiveCharts.SegreHomogeneousChart R p.1 p.2 :=
  Segre.ChartCoordinates.segreChartCoordinate R p.1 p.2 (e.symm i)

theorem segreReindexedChartCoordinates_pivot : segreReindexedChartCoordinates R e p (e p) = 1 := by
  rw [segreReindexedChartCoordinates, e.symm_apply_apply]
  exact Segre.ChartCoordinates.segreChartCoordinate_pivot R p.1 p.2

def segreStandardChartAlgebra :
    ProjectiveChart.Evaluation.projectiveChartRing R d (e p) →ₐ[R] Segre.ProjectiveCharts.SegreHomogeneousChart R p.1 p.2 :=
  ProjectiveChart.Algebra.projectiveChartEvaluationAlg (segreReindexedChartCoordinates R e p) (e p)
    (segreReindexedChartCoordinates_pivot R e p)

theorem segreStandardChartAlgebra_coordinate (i : Fin (d + 1)) :
    segreStandardChartAlgebra R e p (HilbertScheme.Presentations.Polynomial.Dehomogenization.PolynomialProjective.dehomogenize (e p) (X i)) =
      Segre.ChartCoordinates.segreChartCoordinate R p.1 p.2 (e.symm i) :=
  ProjectiveChart.Algebra.projectiveChartEvaluationAlg_coordinate (segreReindexedChartCoordinates R e p) (e p)
    (segreReindexedChartCoordinates_pivot R e p) i

variable {B : Type u} [CommRing B] [Algebra R B]
variable (r : Fin (n + 1) → B) (c : Fin (m + 1) → B)
variable (hr : r p.1.down = 1) (hc : c p.2.down = 1)

def reindexedSegreSectionCoordinates (i : Fin (d + 1)) : B :=
  r (e.symm i).1.down * c (e.symm i).2.down

include hr hc in
theorem reindexedSegreSectionCoordinates_pivot :
    reindexedSegreSectionCoordinates e r c (e p) = 1 := by
  rw [reindexedSegreSectionCoordinates, e.symm_apply_apply, hr, hc, one_mul]

theorem segreStandardChartAlgebra_evaluation :
    (Segre.TensorCoordinates.segreHomogeneousSectionEvaluation R p r c hr hc).comp (segreStandardChartAlgebra R e p) =
      ProjectiveChart.Algebra.projectiveChartEvaluationAlg (reindexedSegreSectionCoordinates e r c) (e p)
        (reindexedSegreSectionCoordinates_pivot e p r c hr hc) := by
  apply ProjectiveChart.Algebra.projectiveChartAlgebra_ext (e p)
  intro i
  change Segre.TensorCoordinates.segreHomogeneousSectionEvaluation R p r c hr hc
      (segreStandardChartAlgebra R e p (HilbertScheme.Presentations.Polynomial.Dehomogenization.PolynomialProjective.dehomogenize (e p) (X i))) = _
  rw [segreStandardChartAlgebra_coordinate, ProjectiveChart.Algebra.projectiveChartEvaluationAlg_coordinate]
  exact Segre.TensorCoordinates.segreHomogeneousSectionEvaluation_coordinate R p r c hr hc
    (e.symm i).1.down (e.symm i).2.down

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ReindexedSegreEvaluation
