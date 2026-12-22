import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Cech.AlternatingNullHomotopy
import Mathlib.Algebra.Homology.Homotopy
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 带系数的 Čech 复形的同伦等价 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Ordered.CoefficientCechHomotopyEquivalence

noncomputable section

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Category _root_.CategoryTheory.Limits _root_.CategoryTheory.Preadditive Opposite _root_.TopologicalSpace
universe u

/-- 在原生基底 Čech 复形上，先投影到有序元组再作交错延拓，
所得的映射与恒等映射同伦。 -/
noncomputable def coefficientCechToOrdered_comp_orderedToCoefficientCechAlternating_homotopy
    {X : Scheme.{u}} {R : Type u} [CommRing R] (coefficientMap : R →+* Γ(X, ⊤)) (M : X.Modules)
    {ι : Type u} [LinearOrder ι] (U : ι → X.Opens) :
    Homotopy
      (OrderedCech.ComplexProjection.coefficientCechToOrdered coefficientMap M U ≫
        CoefficientCech.AlternatingMap.orderedToCoefficientCechAlternating coefficientMap M U)
      (𝟙 (Intrinsic.CoefficientCechComplex.coefficientCechComplex coefficientMap M U)) := by
  refine (Homotopy.equivSubZero
    (f := OrderedCech.ComplexProjection.coefficientCechToOrdered coefficientMap M U ≫
      CoefficientCech.AlternatingMap.orderedToCoefficientCechAlternating coefficientMap M U)
    (g := 𝟙 (Intrinsic.CoefficientCechComplex.coefficientCechComplex coefficientMap M U))).symm ?_
  refine (Homotopy.ofEq
    (Cech.AlternatingNullHomotopy.coefficientCechAlternatingNullHomotopicMap_eq coefficientMap M U).symm).trans ?_
  exact Homotopy.nullHomotopy' fun i j h =>
    Cech.AlternatingNullHomotopy.coefficientCechAlternatingHomotopyComponent coefficientMap M U i j h

/-- 原生基底 Čech 复形与有序基底 Čech 复形同伦等价。 -/
noncomputable def coefficientCechOrderedHomotopyEquiv
    {X : Scheme.{u}} {R : Type u} [CommRing R] (coefficientMap : R →+* Γ(X, ⊤)) (M : X.Modules)
    {ι : Type u} [LinearOrder ι] (U : ι → X.Opens) :
    HomotopyEquiv
      (Intrinsic.CoefficientCechComplex.coefficientCechComplex coefficientMap M U)
      (CoefficientCechComplex.orderedCoefficientCechComplex coefficientMap M U) where
  hom := OrderedCech.ComplexProjection.coefficientCechToOrdered coefficientMap M U
  inv := CoefficientCech.AlternatingMap.orderedToCoefficientCechAlternating coefficientMap M U
  homotopyHomInvId :=
    coefficientCechToOrdered_comp_orderedToCoefficientCechAlternating_homotopy coefficientMap M U
  homotopyInvHomId := Homotopy.ofEq
    (CoefficientCech.AlternatingMap.orderedToCoefficientCechAlternating_comp_coefficientCechToOrdered coefficientMap M U)

/-- 原生基底 Čech 同调与有序基底 Čech 同调在每个次数上都同构。 -/
noncomputable def coefficientCechOrderedHomologyIso
    {X : Scheme.{u}} {R : Type u} [CommRing R] (coefficientMap : R →+* Γ(X, ⊤)) (M : X.Modules)
    {ι : Type u} [LinearOrder ι] (U : ι → X.Opens) (n : ℕ) :
    (Intrinsic.CoefficientCechComplex.coefficientCechComplex coefficientMap M U).homology n ≅
      (CoefficientCechComplex.orderedCoefficientCechComplex coefficientMap M U).homology n :=
  (coefficientCechOrderedHomotopyEquiv coefficientMap M U).toHomologyIso n

/-- 若有序基底 Čech 同调有限，则原生基底 Čech 同调
在每个次数上都有限。 -/
theorem coefficientCechComplex_homology_module_finite_of_orderedCoefficientCechComplex
    {X : Scheme.{u}} {R : Type u} [CommRing R] (coefficientMap : R →+* Γ(X, ⊤)) (M : X.Modules)
    {ι : Type u} [LinearOrder ι] (U : ι → X.Opens) (n : ℕ)
    [Module.Finite R
      ((CoefficientCechComplex.orderedCoefficientCechComplex coefficientMap M U).homology n)] :
    Module.Finite R
      ((Intrinsic.CoefficientCechComplex.coefficientCechComplex coefficientMap M U).homology n) :=
  Module.Finite.equiv
    (coefficientCechOrderedHomologyIso coefficientMap M U n).symm.toLinearEquiv

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Ordered.CoefficientCechHomotopyEquivalence
