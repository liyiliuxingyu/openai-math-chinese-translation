import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.CoefficientCohomology.Additivity
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Additive.FunctorFiniteCoproducts
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 有限余积 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.CoefficientCohomology

noncomputable section

/-! 有限直和保持实际的带系数上同调的有限性。 -/
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
universe u

theorem FinitenessProperty.ZariskiCohomology.CoefficientCohomologyFinite.coproduct {X : Scheme.{u}} {R : Type u} [CommRing R]
    (c : R →+* Γ(X, ⊤)) {ι : Type u} [Finite ι] (M : ι → X.Modules)
    (hM : ∀ i, FinitenessProperty.ZariskiCohomology.CoefficientCohomologyFinite c (M i)) : FinitenessProperty.ZariskiCohomology.CoefficientCohomologyFinite c (∐ M) := by
  intro n
  exact Additive.FunctorFiniteCoproducts.additive_functor_finite_coproduct (Zariski.CohomologyFunctor.ZariskiCohomology.coefficientCohomologyFunctor c n) M (fun i ↦ hM i n)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.CoefficientCohomology
