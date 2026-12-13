import OAI.AlgebraicGeometry.Albanese.Definitions
import OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # Hodge 比较 H -/

namespace OAI.AlgebraicGeometry.Albanese.HodgeComparisonH.CM

noncomputable section

/-! HodgeComparison 的命题陈述，其证明由已完成的形式化给出。 -/

open _root_.CategoryTheory
open _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.MonObj

/-- HodgeComparison 表明，Albanese 映射诱导的拉回是有理 Hodge 结构的同构。 -/
theorem albanese_h1_hodge_iso
    (X : Foundations.Scheme.IntegralProjective.IntegralProjectiveVariety)
    (x₀ : 𝟙_ (Over Foundations.Scheme.ProjectiveSpace.complexBase) ⟶ X.toOver)
    (A : ComplexMultiplication.CMAbelianVariety.CM.AbelianVariety)
    (a : X.toOver ⟶ A.toOver)
    (ha : Definitions.CM.HodgeComparison.IsAlbaneseMap X x₀ A a) :
    ∃ (HA : ComplexMultiplication.WeightOne.CM.WeightOneHodgeStructure (A.variety.rationalCohomology 1))
      (HX : ComplexMultiplication.WeightOne.CM.WeightOneHodgeStructure (X.rationalCohomology 1))
      (e : A.variety.rationalCohomology 1 ≃ₗ[ℚ]
        X.rationalCohomology 1),
      Definitions.CM.HodgeComparison.IsCanonicalH1 A.variety HA ∧
      Definitions.CM.HodgeComparison.IsCanonicalH1 X HX ∧
      e.toLinearMap = (Betti.Scheme.schemeBettiMap (ModuleCat.of ℚ ℚ) 1 a).hom ∧
      ComplexMultiplication.WeightOne.CM.IsHodgeMap HA HX e.toLinearMap ∧
      ComplexMultiplication.WeightOne.CM.IsHodgeMap HX HA e.symm.toLinearMap := by
  exact HodgeComparisonIs.CM.Construction.albanese_h1_hodge_iso X x₀ A a ha

end

end OAI.AlgebraicGeometry.Albanese.HodgeComparisonH.CM
