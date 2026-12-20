import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Generated.SaturatedRoundTrip
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Uniform.GeneratedFamilyRecovery
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 仿射参数等价 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Hilbert.AffineParameterEquivalence

noncomputable section

/-! 在显式的一致界和对数值多项式的有限检验条件下，构造的开概形分类诺特仿射测试概形上的饱和平坦 Hilbert 理想。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {R : CommRingCat.{u}} [IsNoetherianRing R] {S : Scheme.{u}} {n B N : ℕ} {P : Polynomial ℚ}
variable (hN : HilbertScheme.Presentations.Uniform.FamilyCoordinates.GradedHilbert.uniformHilbertFamilyDegree.{u} n P ≤ N)
variable (hflat : Truncated.FinitePersistence.truncatedFlatnessBound n N ≤ B) (htest : Truncated.PolynomialTest.truncatedHilbertTestBound n N ≤ B)
variable (hr : Generated.RankTests.GeneratedHilbertRankTest n P N) (f : Spec R ⟶ S)

def saturatedFlatHilbertAffinePointEquiv : SaturatedFlatIdeals.SaturatedFlatHilbertIdeal R n P ≃
    (Over.mk f ⟶ Truncated.GeneratedParameters.truncatedGeneratedParameters S n B (Uniform.GeneratedCoordinates.generatedHilbertRanks n P N) N) :=
  (Generated.SaturatedRoundTrip.saturatedHilbertGeneratedDataEquiv hN hflat htest hr).trans (Truncated.GeneratedParameters.truncatedGeneratedAffinePointEquiv R f)

def saturatedFlatHilbertAffinePointFamilyIso (I : SaturatedFlatIdeals.SaturatedFlatHilbertIdeal R n P) :
    (Over.pullback (saturatedFlatHilbertAffinePointEquiv hN hflat htest hr f I).left).obj
      (Generated.FlatUniversalFamily.generatedFlatUniversalFamily S n B (Uniform.GeneratedCoordinates.generatedHilbertRanks n P N) N hflat).scheme ≅
        Projective.EmbeddingBaseChange.homogeneousProjectiveFamily I.ideal :=
  Uniform.GeneratedFamilyRecovery.uniformGeneratedFlatParameterFamilyIso I.ideal I.saturated P I.hilbert N hN B hflat f

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Hilbert.AffineParameterEquivalence
