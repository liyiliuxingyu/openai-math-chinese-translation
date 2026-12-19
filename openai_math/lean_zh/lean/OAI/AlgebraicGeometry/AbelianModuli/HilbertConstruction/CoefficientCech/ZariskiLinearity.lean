import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.CoefficientCech.ZariskiComparison
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.CoefficientCech.HomologyScalars
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Zariski.CohomologyFunctor
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # Zariski 上同调的线性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.CoefficientCech.ZariskiLinearity

noncomputable section

/-! 仿射覆盖的 Čech 比较保持每个选定的系数环在实际的 Zariski 上同调上的典范作用。 -/
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.TopologicalSpace _root_.AlgebraicGeometry
universe u

def coefficientCechZariskiModuleIso {X : Scheme.{u}} [X.IsSeparated]
    {R : Type u} [CommRing R] (c : R →+* Γ(X, ⊤))
    (M : X.Modules) [M.IsQuasicoherent]
    {ι : Type u} (U : ι → X.Opens) (hU : ⨆ i, U i = ⊤)
    (haffine : ∀ i, IsAffineOpen (U i)) (n : ℕ) :
    (Intrinsic.CoefficientCechComplex.coefficientCechComplex c M U).homology (n + 1) ≅
      (Zariski.CohomologyFunctor.ZariskiCohomology.coefficientCohomologyFunctor c (n + 1)).obj M := by
  refine ModuleCat.isoMk (ZariskiComparison.coefficientCechZariskiAddIso c M U hU haffine n) ?_
  intro r
  apply ConcreteCategory.hom_ext
  intro x
  have h := ZariskiComparison.coefficientCechZariskiAddIso_naturality c (Global.ModuleScalars.globalModuleScalar M (c r))
    U hU haffine n
  have hm := HomologyScalars.coefficientCech_globalScalar_homologyMap c M U r (n + 1)
  have hv := ConcreteCategory.congr_hom h x
  have hx := ConcreteCategory.congr_hom hm x
  exact ((congrArg (ZariskiComparison.coefficientCechZariskiAddIso c M U hU haffine n).hom hx).symm.trans hv).symm

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.CoefficientCech.ZariskiLinearity
