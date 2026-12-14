import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.AffineProjective.CoordinateMaps
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ProjectiveChart.Preimages
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 坐标图的原像 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.AffineProjective.CoordinatePreimages

noncomputable section

/-! 标准射影坐标图的拉回为指定的主仿射开集。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable (R : CommRingCat.{u}) (A : Type u) [CommRing A] [Algebra R A] {n : ℕ}

theorem affineProjectiveCoordinateMap_preimage (v : Fin (n + 1) → A)
    (i : Fin (n + 1)) (hi : v i = 1) (k : Fin (n + 1)) :
    CoordinateMaps.affineProjectiveCoordinateMap R A v i hi ⁻¹ᵁ
      Proj.basicOpen (Projective.ProjectivePresentations.coordinateGrading R n) (MvPolynomial.X k) = PrimeSpectrum.basicOpen (v k) := by
  rw [CoordinateMaps.affineProjectiveCoordinateMap_global, ProjectiveChart.Preimages.projectiveChartMap_preimage]
  exact basicOpen_eq_of_affine (R := CommRingCat.of A) (v k)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.AffineProjective.CoordinatePreimages
