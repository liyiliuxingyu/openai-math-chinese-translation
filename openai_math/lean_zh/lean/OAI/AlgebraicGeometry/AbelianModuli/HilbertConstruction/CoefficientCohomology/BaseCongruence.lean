import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Zariski.CohomologyFunctor
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Coefficient.GlobalSectionsPushforward
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 基底的一致性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.CoefficientCohomology.BaseCongruence.ZariskiCohomology

noncomputable section

/-! 相等的系数结构映射诱导同一个实际的带系数上同调对象。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
universe u

def coefficientCohomologyCongr {X : Scheme.{u}} {R : Type u} [CommRing R]
    {c d : R →+* Γ(X, ⊤)} (h : c = d) (M : X.Modules) (n : ℕ) :
    (Zariski.CohomologyFunctor.ZariskiCohomology.coefficientCohomologyFunctor c n).obj M ≅ (Zariski.CohomologyFunctor.ZariskiCohomology.coefficientCohomologyFunctor d n).obj M :=
  eqToIso (congrArg (fun z => (Zariski.CohomologyFunctor.ZariskiCohomology.coefficientCohomologyFunctor z n).obj M) h)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.CoefficientCohomology.BaseCongruence.ZariskiCohomology
