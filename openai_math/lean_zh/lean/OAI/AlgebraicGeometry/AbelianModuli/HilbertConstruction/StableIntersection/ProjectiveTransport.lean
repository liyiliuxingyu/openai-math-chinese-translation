import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.StableIntersection.FrameRelationLeft
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.StableIntersection.FrameRelationRight
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 射影比较映射 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.StableIntersection.ProjectiveTransport

noncomputable section

/-! 将已缓存的两个归一化标架比较映射复合，得到相应的射影同构。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
universe u
variable (R : Type u) [CommRing R] {A : Type u} [CommRing A] [Algebra R A]
variable {n m : ℕ} (i : Fin m) (j k : Stable.BalancedFrameIndex.StableBalancedFrameIndex.{u} (n + 1) m)
theorem stableChartIntersection_frameRelated
    (ρ : Balanced.FrameChartCoordinates.balancedDeterminantChartRing R i (j.intersection k).exponent (j.intersection k).balanced →ₐ[R] A) :
    Configuration.ProjectiveTransport.ConfigurationFrameRelated
      (Stable.ChartNormalizedRankPoints.stableChartNormalizedPointVectors R i j
        (ρ.comp (Balanced.IntersectionAlgebraMaps.balancedChartIntersectionLeftAlg R i j.exponent k.exponent j.balanced k.balanced)))
      (Stable.ChartNormalizedRankPoints.stableChartNormalizedPointVectors R i k
        (ρ.comp (Balanced.IntersectionAlgebraMaps.balancedChartIntersectionRightAlg R i j.exponent k.exponent j.balanced k.balanced))) :=
  (FrameRelationLeft.stableChartIntersection_LeftFrameRelated R i j k ρ).symm.trans
    (FrameRelationRight.stableChartIntersection_RightFrameRelated R i j k ρ)

def stableChartIntersectionProjectiveIso
    (ρ : Balanced.FrameChartCoordinates.balancedDeterminantChartRing R i (j.intersection k).exponent (j.intersection k).balanced →ₐ[R] A) :
    Projective.ProjectivePresentations.affineProjectiveSpace A n ≅ Projective.ProjectivePresentations.affineProjectiveSpace A n :=
  Configuration.ProjectiveTransport.configurationProjectiveTransport
    (Stable.ChartNormalizedRankPoints.stableChartNormalizedPointVectors R i j
      (ρ.comp (Balanced.IntersectionAlgebraMaps.balancedChartIntersectionLeftAlg R i j.exponent k.exponent j.balanced k.balanced)))
    (Stable.ChartNormalizedRankPoints.stableChartNormalizedPointVectors R i k
      (ρ.comp (Balanced.IntersectionAlgebraMaps.balancedChartIntersectionRightAlg R i j.exponent k.exponent j.balanced k.balanced)))
    (stableChartIntersection_frameRelated R i j k ρ)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.StableIntersection.ProjectiveTransport
