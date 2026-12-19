import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Zariski.ConnectingHomomorphism
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 连接映射 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Coefficient.ConnectingMap.ZariskiCohomology

noncomputable section

/-! 连接同态是典范的带系数上同调模之间的实际线性态射。 -/
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
universe u

def coefficientConnectingMap {X : Scheme.{u}} {R : Type u} [CommRing R]
    (c : R →+* Γ(X, ⊤)) {S : ShortComplex X.Modules} (hS : S.ShortExact) (n : ℕ) :
    (Zariski.CohomologyFunctor.ZariskiCohomology.coefficientCohomologyFunctor c n).obj S.X₃ ⟶
      (Zariski.CohomologyFunctor.ZariskiCohomology.coefficientCohomologyFunctor c (n + 1)).obj S.X₁ :=
  ModuleCat.homMk (AddCommGrpCat.ofHom (Zariski.ConnectingHomomorphism.ZariskiCohomology.cohomologyConnecting hS n)) (by
    intro r
    apply ConcreteCategory.hom_ext
    intro x
    exact (Zariski.ConnectingHomomorphism.ZariskiCohomology.cohomologyConnecting_coefficient_smul c hS n r x).symm)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Coefficient.ConnectingMap.ZariskiCohomology
