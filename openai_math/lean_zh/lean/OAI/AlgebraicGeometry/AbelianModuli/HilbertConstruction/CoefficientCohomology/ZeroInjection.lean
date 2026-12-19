import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.CoefficientCohomology.ExactPairs
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 零次上同调上的单射 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.CoefficientCohomology.ZeroInjection.ZariskiCohomology

noncomputable section

/-! 模层的单态射在实际的零次带系数上同调上诱导单射。 -/
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
universe u

theorem coefficientCohomology_zero_injective {X : Scheme.{u}} {R : Type u} [CommRing R]
    (c : R →+* Γ(X, ⊤)) {M N : X.Modules} (f : M ⟶ N) [hf : Mono f] :
    Function.Injective ((Zariski.CohomologyFunctor.ZariskiCohomology.coefficientCohomologyFunctor c 0).map f).hom := by
  let F : X.Modules ⥤ ModuleCat.{u} Γ(X, ⊤) :=
    SheafOfModules.evaluation X.ringCatSheaf (.op ⊤)
  have : PreservesFiniteLimits F :=
    SheafOfModules.Finite.evaluationPreservesFiniteLimits X.ringCatSheaf (.op ⊤)
  have hmono : Mono (F.map f) := @Functor.map_mono _ _ _ _ F _ N M f hf
  intro x y hxy
  apply (Zariski.Cohomology.ZariskiCohomology.hZeroEquivGlobalSections M).injective
  apply (ModuleCat.mono_iff_injective (f.val.app (.op ⊤))).mp hmono
  change f.app ⊤ (Zariski.Cohomology.ZariskiCohomology.hZeroEquivGlobalSections M x) = f.app ⊤ (Zariski.Cohomology.ZariskiCohomology.hZeroEquivGlobalSections M y)
  exact (Zariski.Cohomology.ZariskiCohomology.hZeroEquivGlobalSections_naturality f x).trans
    ((congrArg (Zariski.Cohomology.ZariskiCohomology.hZeroEquivGlobalSections N) hxy).trans
      (Zariski.Cohomology.ZariskiCohomology.hZeroEquivGlobalSections_naturality f y).symm)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.CoefficientCohomology.ZeroInjection.ZariskiCohomology
