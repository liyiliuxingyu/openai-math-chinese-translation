import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Ordered.CoefficientCechHomotopyEquivalence
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.CoefficientCech.ZariskiLinearity
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 扎里斯基比较 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.OrderedCech.ZariskiComparison

noncomputable section

/-! 对分离概形的仿射覆盖，有界的带系数有序 Čech 复形在每个正次数上都计算出真正的扎里斯基上同调。 -/
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.TopologicalSpace _root_.AlgebraicGeometry
universe u

def orderedCechZariskiModuleIso {X : Scheme.{u}} [X.IsSeparated]
    {R : Type u} [CommRing R] (c : R →+* Γ(X, ⊤)) (M : X.Modules) [M.IsQuasicoherent]
    {ι : Type u} [LinearOrder ι] (U : ι → X.Opens) (hU : ⨆ i, U i = ⊤)
    (haffine : ∀ i, IsAffineOpen (U i)) (n : ℕ) :
    (Ordered.CoefficientCechComplex.orderedCoefficientCechComplex c M U).homology (n + 1) ≅
      (Zariski.CohomologyFunctor.ZariskiCohomology.coefficientCohomologyFunctor c (n + 1)).obj M :=
  (Ordered.CoefficientCechHomotopyEquivalence.coefficientCechOrderedHomologyIso c M U (n + 1)).symm ≪≫
    CoefficientCech.ZariskiLinearity.coefficientCechZariskiModuleIso c M U hU haffine n

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.OrderedCech.ZariskiComparison
