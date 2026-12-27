import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.SmoothHilbert.AffineUniqueness
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Smooth.ClosedFamilyPullbacks
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 相对情形下的仿射参数点 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 为光滑相对 Hilbert 族选取仿射参数点，从中可精确恢复嵌入的仿射族。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {S : Scheme.{u}} {T : Over S} {n B N : ℕ} {P : Polynomial ℚ}
variable (F : RelativeProjective.Families.RelativeProjectiveHilbertFamily T.left n P) [Smooth F.family.scheme.hom]
variable (hN : HilbertScheme.Presentations.Uniform.FamilyCoordinates.GradedHilbert.uniformHilbertFamilyDegree.{u} n P ≤ N) (hflat : Truncated.FinitePersistence.truncatedFlatnessBound n N ≤ B)

def RelativeProjective.Families.RelativeProjectiveHilbertFamily.smoothAffinePoint {R : CommRingCat.{u}} (x : Spec R ⟶ T.left) :
    Over.mk (x ≫ T.hom) ⟶ Truncated.GeneratedParameters.truncatedGeneratedParameters S n B (Uniform.GeneratedCoordinates.generatedHilbertRanks n P N) N := by
  have : Smooth (F.affineFamily x).val.scheme.hom := F.affineFamily_smooth x
  exact (SmoothHilbert.AffineExistence.smoothHilbertAffinePoint_exists (F.affineFamily x) hN hflat (x ≫ T.hom)).choose

theorem RelativeProjective.Families.RelativeProjectiveHilbertFamily.smoothAffinePoint_pullback {R : CommRingCat.{u}} (x : Spec R ⟶ T.left) :
    Generated.PullbackAffineCharts.generatedPullbackFamilyAtAffinePoint (F.smoothAffinePoint hN hflat x).left hflat = (F.affineFamily x).val := by
  have : Smooth (F.affineFamily x).val.scheme.hom := F.affineFamily_smooth x
  exact (SmoothHilbert.AffineExistence.smoothHilbertAffinePoint_exists (F.affineFamily x) hN hflat (x ≫ T.hom)).choose_spec

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
