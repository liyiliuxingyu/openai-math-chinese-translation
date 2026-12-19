import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.CoefficientCech.ForgetNaturality
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 同调的遗忘 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.CoefficientCech.HomologyForget

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.TopologicalSpace _root_.AlgebraicGeometry
universe u

/-- 遗忘 Čech 同调上的基环模结构，就恢复了
原有的加性 Čech 复形的同调。 -/
noncomputable def coefficientCechComplexHomologyForgetIso
    {X : Scheme.{u}} {R : Type u} [CommRing R] (ρ : R →+* Γ(X, ⊤)) (M : X.Modules)
    {ι : Type u} (U : ι → X.Opens) (n : ℕ) :
    (Module.ProductForget.moduleForget R).obj ((Intrinsic.CoefficientCechComplex.coefficientCechComplex ρ M U).homology n) ≅
      ((cechComplexFunctor U).obj (UnderlyingAdditiveSheafExactness.ModuleSheaf.sheaf M).obj).homology n :=
  (((Intrinsic.CoefficientCechComplex.coefficientCechComplex ρ M U).sc n).mapHomologyIso
    (Module.ProductForget.moduleForget R)).symm ≪≫
      HomologicalComplex.homologyMapIso
        (ComplexForget.coefficientCechComplexForgetIso ρ M U) n

/-- 遗忘模结构所得的同调比较的正向映射，是先作映射后同调的比较，
再作逐次遗忘同构诱导的同调映射。 -/
@[simp]
theorem coefficientCechComplexHomologyForgetIso_hom
    {X : Scheme.{u}} {R : Type u} [CommRing R] (ρ : R →+* Γ(X, ⊤)) (M : X.Modules)
    {ι : Type u} (U : ι → X.Opens) (n : ℕ) :
    (coefficientCechComplexHomologyForgetIso ρ M U n).hom =
      (((Intrinsic.CoefficientCechComplex.coefficientCechComplex ρ M U).sc n).mapHomologyIso
          (Module.ProductForget.moduleForget R)).inv ≫
        HomologicalComplex.homologyMap
          (ComplexForget.coefficientCechComplexForgetIso ρ M U).hom n :=
  rfl

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.CoefficientCech.HomologyForget
