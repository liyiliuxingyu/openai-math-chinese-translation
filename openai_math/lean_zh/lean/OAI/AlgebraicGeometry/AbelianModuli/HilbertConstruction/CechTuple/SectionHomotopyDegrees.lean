import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.CechTuple.SectionHomotopyIdentity
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 截面同伦的各次分量 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.CechTuple.SectionHomotopyDegrees

noncomputable section

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Category _root_.CategoryTheory.Limits _root_.CategoryTheory.Preadditive Opposite _root_.TopologicalSpace
universe u

open Set

/-- 零次处提升后的同伦为零。 -/
@[simp]
theorem coefficientCechAlternatingHomotopyF_zero
    {X : Scheme.{u}} {R : Type u} [CommRing R] (coefficientMap : R →+* Γ(X, ⊤)) (M : X.Modules)
    {ι : Type u} [LinearOrder ι] (U : ι → X.Opens) :
    SectionHomotopy.coefficientCechAlternatingHomotopyF coefficientMap M U 0 = 0 := by
  change SectionMaps.coefficientCechTupleMapF coefficientMap M U
      (0 : FreeCech.TupleChains.CechTupleChain ι 0 →ₗ[ℤ] FreeCech.TupleChains.CechTupleChain ι 1) _ = 0
  exact SectionZero.coefficientCechTupleMapF_zero coefficientMap M U 0 1

/-- 零次处同伦的低次项为零。 -/
@[simp]
theorem coefficientCechAlternatingHomotopyPreviousF_zero
    {X : Scheme.{u}} {R : Type u} [CommRing R] (coefficientMap : R →+* Γ(X, ⊤)) (M : X.Modules)
    {ι : Type u} [LinearOrder ι] (U : ι → X.Opens) :
    SectionHomotopy.coefficientCechAlternatingHomotopyPreviousF coefficientMap M U 0 = 0 := by
  change SectionMaps.coefficientCechTupleMapF coefficientMap M U
      (0 : FreeCech.TupleChains.CechTupleChain ι 0 →ₗ[ℤ] FreeCech.TupleChains.CechTupleChain ι 0) _ = 0
  exact SectionZero.coefficientCechTupleMapF_zero coefficientMap M U 0 0

/-- 在正次数上，同伦的低次项为 `H d`。 -/
theorem coefficientCechAlternatingHomotopyPreviousF_succ
    {X : Scheme.{u}} {R : Type u} [CommRing R] (coefficientMap : R →+* Γ(X, ⊤)) (M : X.Modules)
    {ι : Type u} [LinearOrder ι] (U : ι → X.Opens) (n : ℕ) :
    SectionHomotopy.coefficientCechAlternatingHomotopyPreviousF coefficientMap M U (n + 1) =
      SectionHomotopy.coefficientCechAlternatingHomotopyF coefficientMap M U n ≫
        (Intrinsic.CoefficientCechComplex.coefficientCechComplex coefficientMap M U).d n (n + 1) := by
  change SectionMaps.coefficientCechTupleMapF coefficientMap M U
      ((FreeCech.TupleRecursiveHomotopy.cechTupleAlternatingHomotopy n).comp
        (FreeCech.TupleChains.cechTupleBoundary n)) _ =
    SectionHomotopy.coefficientCechAlternatingHomotopyF coefficientMap M U n ≫
      (Intrinsic.CoefficientCechComplex.coefficientCechComplex coefficientMap M U).d n (n + 1)
  calc
    SectionMaps.coefficientCechTupleMapF coefficientMap M U
          ((FreeCech.TupleRecursiveHomotopy.cechTupleAlternatingHomotopy n).comp
            (FreeCech.TupleChains.cechTupleBoundary n)) _ =
        SectionMaps.coefficientCechTupleMapF coefficientMap M U
            (FreeCech.TupleRecursiveHomotopy.cechTupleAlternatingHomotopy n)
            (FreeCech.TupleHomotopySupport.cechTupleAlternatingHomotopy_supportNonincreasing n) ≫
          SectionMaps.coefficientCechTupleMapF coefficientMap M U
            (FreeCech.TupleChains.cechTupleBoundary n)
            (SupportFunctoriality.cechTupleBoundary_supportNonincreasing n) := by
      exact SectionComposition.coefficientCechTupleMapF_comp coefficientMap M U
        (FreeCech.TupleChains.cechTupleBoundary n)
        (FreeCech.TupleRecursiveHomotopy.cechTupleAlternatingHomotopy n)
        (SupportFunctoriality.cechTupleBoundary_supportNonincreasing n)
        (FreeCech.TupleHomotopySupport.cechTupleAlternatingHomotopy_supportNonincreasing n)
    _ = SectionHomotopy.coefficientCechAlternatingHomotopyF coefficientMap M U n ≫
          (Intrinsic.CoefficientCechComplex.coefficientCechComplex coefficientMap M U).d n (n + 1) := by
      rw [SectionBoundary.coefficientCechTupleMapF_boundary]
      rfl

/-- 基底上的 Čech 交错同伦等式在零次的情形。 -/
theorem coefficientCechAlternatingHomotopy_identity_zero
    {X : Scheme.{u}} {R : Type u} [CommRing R] (coefficientMap : R →+* Γ(X, ⊤)) (M : X.Modules)
    {ι : Type u} [LinearOrder ι] (U : ι → X.Opens) :
    (Intrinsic.CoefficientCechComplex.coefficientCechComplex coefficientMap M U).d 0 1 ≫
        SectionHomotopy.coefficientCechAlternatingHomotopyF coefficientMap M U 0 =
      OrderedCech.FormalProjection.coefficientCechToOrderedF coefficientMap M U 0 ≫
          CoefficientCech.AlternatingExtension.orderedToCoefficientCechAlternatingF coefficientMap M U 0 -
        𝟙 (Intrinsic.CoefficientCechComplex.coefficientCechComplex coefficientMap M U).X 0 := by
  simpa using SectionHomotopyIdentity.coefficientCechAlternatingHomotopy_identity coefficientMap M U 0

/-- 基底上的 Čech 交错同伦等式在正次数的情形。 -/
theorem coefficientCechAlternatingHomotopy_identity_succ
    {X : Scheme.{u}} {R : Type u} [CommRing R] (coefficientMap : R →+* Γ(X, ⊤)) (M : X.Modules)
    {ι : Type u} [LinearOrder ι] (U : ι → X.Opens) (n : ℕ) :
    (Intrinsic.CoefficientCechComplex.coefficientCechComplex coefficientMap M U).d (n + 1) (n + 2) ≫
          SectionHomotopy.coefficientCechAlternatingHomotopyF coefficientMap M U (n + 1) +
        SectionHomotopy.coefficientCechAlternatingHomotopyF coefficientMap M U n ≫
          (Intrinsic.CoefficientCechComplex.coefficientCechComplex coefficientMap M U).d n (n + 1) =
      OrderedCech.FormalProjection.coefficientCechToOrderedF coefficientMap M U (n + 1) ≫
          CoefficientCech.AlternatingExtension.orderedToCoefficientCechAlternatingF coefficientMap M U (n + 1) -
        𝟙 (Intrinsic.CoefficientCechComplex.coefficientCechComplex coefficientMap M U).X (n + 1) := by
  rw [← coefficientCechAlternatingHomotopyPreviousF_succ coefficientMap M U n]
  exact SectionHomotopyIdentity.coefficientCechAlternatingHomotopy_identity coefficientMap M U (n + 1)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.CechTuple.SectionHomotopyDegrees
