import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.CoefficientCohomology.Additivity
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 同构性质 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.CoefficientCohomology.IsomorphismProperty

noncomputable section

/-! 实际的带系数上同调的有限性在层的实际同构下不变。 -/
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry _root_.TopologicalSpace
open _root_.AlgebraicGeometry.Scheme.Modules
universe u
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.CoefficientCohomology.Additivity.ZariskiCohomology

instance coefficientCohomologyFinite_closedUnderIsomorphisms
    {X : Scheme.{u}} {R : Type u} [CommRing R] (c : R →+* Γ(X, ⊤)) :
    (FinitenessProperty.ZariskiCohomology.CoefficientCohomologyFinite c).IsClosedUnderIsomorphisms where
  of_iso e h := FinitenessProperty.ZariskiCohomology.CoefficientCohomologyFinite.of_iso c e h

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.CoefficientCohomology.IsomorphismProperty
