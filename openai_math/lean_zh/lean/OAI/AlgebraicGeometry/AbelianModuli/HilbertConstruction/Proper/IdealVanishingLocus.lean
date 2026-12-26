import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.IdentityParameterIdealRecovery
import OAI.AlgebraicGeometry.HilbertScheme.Presentations.Proper.FamilyIdealVanishing
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 理想的消失轨迹 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Proper.IdealVanishingLocus

noncomputable section

/-! 局部诺特基底上的固有平坦族上的理想有一个具体的闭消失轨迹，且在基底上的所有测试概形上都给出其精确判别条件。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

theorem proper_over_ideal_vanishing_closed_locus
    {S : Scheme.{u}} [IsLocallyNoetherian S] (X : Over S) [IsProper X.hom] [Flat X.hom]
    (I : X.left.IdealSheafData) :
    ∃ (Z : Over S) (j : Z ⟶ Over.mk (𝟙 S)), IsClosedImmersion j.left ∧
      ∀ T : Over S, I.comap (IdentityParameterIdealRecovery.overProductSourceMap X T) = ⊥ ↔
        ∃! y : T ⟶ Z, y ≫ j = Over.mkIdTerminal.from T := by
  have : IsLocallyNoetherian (Over.mk (𝟙 S)).left := inferInstanceAs (IsLocallyNoetherian S)
  obtain ⟨Z, j, hj, htest, _⟩ := HilbertScheme.Presentations.Proper.FamilyIdealVanishing.Core.proper_family_ideal_vanishing_closed_locus X
    (B := Over.mk (𝟙 S)) (I.comap (IdentityParameterIdealRecovery.overProductSourceMap X (Over.mk (𝟙 S))))
  refine ⟨Z, j, hj, fun T => ?_⟩
  have h := htest T (Over.mkIdTerminal.from T)
  rw [IdentityParameterIdealRecovery.identityParameter_ideal_recovery] at h
  exact h

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Proper.IdealVanishingLocus
