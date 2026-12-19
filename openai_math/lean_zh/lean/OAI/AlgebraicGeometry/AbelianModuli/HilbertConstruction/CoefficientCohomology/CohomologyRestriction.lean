import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Zariski.CohomologyFunctor
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 上同调的限制 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.CoefficientCohomology.CohomologyRestriction

noncomputable section

/-! 系数的标量限制与实际的层上同调可交换。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
universe u

def coefficientCohomologyRestrictionIso
    {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    {X : Scheme.{u}} (c : S →+* Γ(X, ⊤)) (M : X.Modules) (q : ℕ) :
    (ModuleCat.restrictScalars.{u} f).obj
        ((Zariski.CohomologyFunctor.ZariskiCohomology.coefficientCohomologyFunctor c q).obj M) ≅
      (Zariski.CohomologyFunctor.ZariskiCohomology.coefficientCohomologyFunctor (c.comp f) q).obj M :=
  ((ModuleCat.restrictScalarsComp.{u} f c).app
    ((Zariski.CohomologyFunctor.ZariskiCohomology.globalCohomologyFunctor X q).obj M)).symm

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.CoefficientCohomology.CohomologyRestriction
