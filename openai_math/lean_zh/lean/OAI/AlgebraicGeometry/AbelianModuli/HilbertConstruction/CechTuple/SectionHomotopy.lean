import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.CechTuple.SectionZero
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 截面的同伦 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.CechTuple.SectionHomotopy

noncomputable section

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Category _root_.CategoryTheory.Limits _root_.CategoryTheory.Preadditive Opposite _root_.TopologicalSpace
universe u

open Set

/-- 将保持支集的元组同伦提升到基底上的原生 Čech 余链。 -/
noncomputable def coefficientCechAlternatingHomotopyF
    {X : Scheme.{u}} {R : Type u} [CommRing R] (coefficientMap : R →+* Γ(X, ⊤)) (M : X.Modules)
    {ι : Type u} [LinearOrder ι] (U : ι → X.Opens) (n : ℕ) :
    (Intrinsic.CoefficientCechComplex.coefficientCechComplex coefficientMap M U).X (n + 1) ⟶
      (Intrinsic.CoefficientCechComplex.coefficientCechComplex coefficientMap M U).X n :=
  SectionMaps.coefficientCechTupleMapF coefficientMap M U
    (FreeCech.TupleRecursiveHomotopy.cechTupleAlternatingHomotopy n)
    (FreeCech.TupleHomotopySupport.cechTupleAlternatingHomotopy_supportNonincreasing n)

/-- 在基底上的原生 Čech 同伦恒等式中，提升后的低次项 `H d`。 -/
noncomputable def coefficientCechAlternatingHomotopyPreviousF
    {X : Scheme.{u}} {R : Type u} [CommRing R] (coefficientMap : R →+* Γ(X, ⊤)) (M : X.Modules)
    {ι : Type u} [LinearOrder ι] (U : ι → X.Opens) (n : ℕ) :
    (Intrinsic.CoefficientCechComplex.coefficientCechComplex coefficientMap M U).X n ⟶
      (Intrinsic.CoefficientCechComplex.coefficientCechComplex coefficientMap M U).X n :=
  SectionMaps.coefficientCechTupleMapF coefficientMap M U
    (FreeCech.TupleRecursiveHomotopy.cechTupleAlternatingHomotopyPrevious n)
    (SupportFunctoriality.cechTupleAlternatingHomotopyPrevious_supportNonincreasing n)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.CechTuple.SectionHomotopy
