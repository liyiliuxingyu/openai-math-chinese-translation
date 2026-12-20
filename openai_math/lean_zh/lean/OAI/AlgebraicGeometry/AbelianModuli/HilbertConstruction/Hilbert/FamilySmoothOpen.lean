import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Proper.SmoothOpenClassification
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.SmoothHilbert.ClassifierNaturality
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 族的光滑开子集 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 每个相对射影 Hilbert 族在基底上都有一个实际的开子集，恰好分类其光滑拉回。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {S : Scheme.{u}} {n : ℕ} {P : Polynomial ℚ} (F : RelativeProjective.Families.RelativeProjectiveHilbertFamily S n P)

def RelativeProjective.Families.RelativeProjectiveHilbertFamily.smoothBaseOpen : S.Opens := by
  have : IsProper F.family.scheme.hom := F.family.proper
  have : LocallyOfFinitePresentation F.family.scheme.hom := F.family.locallyFinitePresentation
  exact Proper.SmoothBaseOpen.properSmoothBaseOpen F.family.scheme.hom

theorem RelativeProjective.Families.RelativeProjectiveHilbertFamily.pullback_smooth_iff_range {T : Scheme.{u}} (c : T ⟶ S) :
    Smooth (F.pullback c).family.scheme.hom ↔ Set.range c ⊆ F.smoothBaseOpen := by
  have : IsProper F.family.scheme.hom := F.family.proper
  have : Flat F.family.scheme.hom := F.family.flat
  have : LocallyOfFinitePresentation F.family.scheme.hom := F.family.locallyFinitePresentation
  exact Proper.SmoothOpenClassification.smooth_recovery_iff_range_subset_properSmoothBaseOpen _ _ F.family.scheme.hom c
    (ClosedFamily.Transport.closedFamilyTransport_isPullback (RelativeProjective.BaseMaps.relativeProjectiveBaseMap c n) c
      (RelativeProjective.BaseMaps.relativeProjectiveBaseMap_isPullback c n) F.family.ideal)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
