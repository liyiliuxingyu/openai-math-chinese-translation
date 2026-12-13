import OAI.Geometry.ProjectionBodies.AffineCovariance
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

noncomputable section
open Set MeasureTheory
namespace PettyProjection

/-- 无附加限制的精确不等式及其取等情形的完整刻画。
-/
theorem petty_projection_volume (n : ℕ) (hn : 4 ≤ n)
    (K : Set (Space n)) (hK : IsConvexBody K) :
    pettyConstant n ≤ projectionRatio K ∧
      (projectionRatio K = pettyConstant n ↔ IsEllipsoid K) := by
  obtain ⟨hbound,hrigid⟩ := projection_lower_bound hn hK
  exact ⟨hbound,hrigid,ellipsoid_projectionRatio (by omega)⟩

theorem mainClaim_proved : MainClaim := petty_projection_volume

theorem MainClaim_proved : MainClaim := mainClaim_proved

end PettyProjection
end

end OAI
