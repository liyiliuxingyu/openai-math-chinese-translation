import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Chart.OverlapDeterminants
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Chart.PermutationCoherence
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Chart.SubmoduleBaseChange
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Grassmann.ChartMaps
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Quotient.ChartInverses
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 置换诱导的变换 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Grassmann

noncomputable section

/-! 由置换得到的 Grassmann 坐标图变换与任意标量扩张可交换。 -/

universe u v

variable {R : Type u} {B : Type v} [CommRing R] [CommRing B] {k l : ℕ}

/-- 另一组标架的有效性在任意系数环映射下保持不变。 -/
theorem Charts.GrassmannChart.overlap_map (φ : R →+* B) (c : Charts.GrassmannChart R (Fin l → R) k)
    (τ : Equiv.Perm (Fin k ⊕ Fin l))
    (h : Function.Bijective ((Charts.grassmannQuotientChartEquiv c).firstBlock
      (Chart.CoordinatePermutations.chartCoordinatePermutation R τ).toLinearMap)) :
    Function.Bijective ((Charts.grassmannQuotientChartEquiv (Charts.GrassmannChart.map φ c)).firstBlock
      (Chart.CoordinatePermutations.chartCoordinatePermutation B τ).toLinearMap) := by
  apply (Chart.OverlapDeterminants.quotientChart_overlap_iff _ τ).mpr
  change IsUnit (Chart.OverlapMatrices.chartOverlapMatrix (PolynomialCoordinates.grassmannChartMatrixEquiv (Charts.GrassmannChart.map φ c)) τ).det
  rw [Charts.GrassmannChart.map_matrix]
  exact (Chart.OverlapMatrices.chartOverlapDet_naturality φ (PolynomialCoordinates.grassmannChartMatrixEquiv c) τ) ▸
    ((Chart.OverlapDeterminants.quotientChart_overlap_iff _ τ).mp h).map φ

/-- 在置换环境坐标所得的坐标图中表示同一个商。 -/
def Charts.GrassmannChart.permute (c : Charts.GrassmannChart R (Fin l → R) k) (τ : Equiv.Perm (Fin k ⊕ Fin l))
    (h : Function.Bijective ((Charts.grassmannQuotientChartEquiv c).firstBlock
      (Chart.CoordinatePermutations.chartCoordinatePermutation R τ).toLinearMap)) : Charts.GrassmannChart R (Fin l → R) k :=
  Charts.grassmannQuotientChartEquiv.symm ((Charts.grassmannQuotientChartEquiv c).transition
    (Chart.CoordinatePermutations.chartCoordinatePermutation R τ).toLinearMap h)

/-- 变换通过取实际原像来改变定义子模。 -/
theorem Charts.GrassmannChart.permute_kernel (c : Charts.GrassmannChart R (Fin l → R) k) (τ : Equiv.Perm (Fin k ⊕ Fin l))
    (h : Function.Bijective ((Charts.grassmannQuotientChartEquiv c).firstBlock
      (Chart.CoordinatePermutations.chartCoordinatePermutation R τ).toLinearMap)) :
    (Charts.GrassmannChart.permute c τ h).val.toSubmodule = c.val.toSubmodule.comap (Chart.CoordinatePermutations.chartCoordinatePermutation R τ).toLinearMap :=
  (Charts.grassmannQuotientChartEquiv c).transition_kernel _ h

/-- 变换关于相应商的定义子模的标量扩张是自然的。 -/
theorem Charts.GrassmannChart.permute_naturality (φ : R →+* B) (c : Charts.GrassmannChart R (Fin l → R) k)
    (τ : Equiv.Perm (Fin k ⊕ Fin l))
    (h : Function.Bijective ((Charts.grassmannQuotientChartEquiv c).firstBlock
      (Chart.CoordinatePermutations.chartCoordinatePermutation R τ).toLinearMap)) :
    Charts.GrassmannChart.map φ (Charts.GrassmannChart.permute c τ h) = Charts.GrassmannChart.permute (Charts.GrassmannChart.map φ c) τ (Charts.GrassmannChart.overlap_map φ c τ h) := by
  apply Subtype.ext
  apply Module.Grassmannian.ext
  rw [Charts.GrassmannChart.map_kernel, Charts.GrassmannChart.permute_kernel, Charts.GrassmannChart.permute_kernel, Charts.GrassmannChart.map_kernel]
  exact Chart.SubmoduleBaseChange.span_image_comap_equiv (Matrix.ChartBaseChange.chartPairMap φ k l) (Chart.CoordinatePermutations.chartCoordinatePermutation R τ)
    (Chart.CoordinatePermutations.chartCoordinatePermutation B τ) (Chart.CoordinatePermutations.chartCoordinatePermutation_naturality φ τ) c.val.toSubmodule

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Grassmann
