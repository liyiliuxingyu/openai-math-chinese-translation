import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.CechTuple.SectionRestrictions
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 截面行 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.CechTuple.SectionRows

noncomputable section

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Category _root_.CategoryTheory.Limits _root_.CategoryTheory.Preadditive Opposite _root_.TopologicalSpace
universe u

open Set

/-- 元组行中的一个基项，其中不满足支集条件的项被舍去。 -/
noncomputable def coefficientCechTupleRowBasis
    {X : Scheme.{u}} {R : Type u} [CommRing R] (coefficientMap : R →+* Γ(X, ⊤)) (M : X.Modules)
    {ι : Type u} (U : ι → X.Opens) {n m : ℕ}
    (i : Fin (n + 1) → ι) (j : Fin (m + 1) → ι) :
    (Intrinsic.CoefficientCechComplex.coefficientCechComplex coefficientMap M U).X m ⟶ Ordered.CoefficientCechTerms.coefficientCechFactor coefficientMap M U n i := by
  classical
  let p : (Intrinsic.CoefficientCechComplex.coefficientCechComplex coefficientMap M U).X m ⟶
      Ordered.CoefficientCechTerms.coefficientCechFactor coefficientMap M U m j :=
    Pi.π (fun q : Fin (m + 1) → ι =>
      Ordered.CoefficientCechTerms.coefficientCechFactor coefficientMap M U m q) j
  exact if h : Set.range j ⊆ Set.range i then
    p ≫ SectionRestrictions.coefficientCechTupleRestriction coefficientMap M U i j h
  else 0

theorem coefficientCechTupleRowBasis_of_subset
    {X : Scheme.{u}} {R : Type u} [CommRing R] (coefficientMap : R →+* Γ(X, ⊤)) (M : X.Modules)
    {ι : Type u} (U : ι → X.Opens) {n m : ℕ}
    (i : Fin (n + 1) → ι) (j : Fin (m + 1) → ι)
    (h : Set.range j ⊆ Set.range i) :
    coefficientCechTupleRowBasis coefficientMap M U i j =
      Pi.π (fun q : Fin (m + 1) → ι =>
          Ordered.CoefficientCechTerms.coefficientCechFactor coefficientMap M U m q) j ≫
        SectionRestrictions.coefficientCechTupleRestriction coefficientMap M U i j h := by
  classical
  simp [coefficientCechTupleRowBasis, h]
  congr

theorem coefficientCechTupleRowBasis_of_not_subset
    {X : Scheme.{u}} {R : Type u} [CommRing R] (coefficientMap : R →+* Γ(X, ⊤)) (M : X.Modules)
    {ι : Type u} (U : ι → X.Opens) {n m : ℕ}
    (i : Fin (n + 1) → ι) (j : Fin (m + 1) → ι)
    (h : ¬Set.range j ⊆ Set.range i) :
    coefficientCechTupleRowBasis coefficientMap M U i j = 0 := by
  classical
  simp [coefficientCechTupleRowBasis, h]

/-- 满足支集条件的行基项可与元组因子的限制映射复合。 -/
theorem coefficientCechTupleRowBasis_comp_restriction
    {X : Scheme.{u}} {R : Type u} [CommRing R] (coefficientMap : R →+* Γ(X, ⊤)) (M : X.Modules)
    {ι : Type u} (U : ι → X.Opens) {n m l : ℕ}
    (i : Fin (n + 1) → ι) (j : Fin (m + 1) → ι)
    (k : Fin (l + 1) → ι) (hkj : Set.range k ⊆ Set.range j)
    (hji : Set.range j ⊆ Set.range i) :
    coefficientCechTupleRowBasis coefficientMap M U j k ≫
        SectionRestrictions.coefficientCechTupleRestriction coefficientMap M U i j hji =
      coefficientCechTupleRowBasis coefficientMap M U i k := by
  let p : (Intrinsic.CoefficientCechComplex.coefficientCechComplex coefficientMap M U).X l ⟶
      Ordered.CoefficientCechTerms.coefficientCechFactor coefficientMap M U l k :=
    Pi.π (fun q : Fin (l + 1) → ι =>
      Ordered.CoefficientCechTerms.coefficientCechFactor coefficientMap M U l q) k
  calc
    coefficientCechTupleRowBasis coefficientMap M U j k ≫
          SectionRestrictions.coefficientCechTupleRestriction coefficientMap M U i j hji =
        (p ≫ SectionRestrictions.coefficientCechTupleRestriction coefficientMap M U j k hkj) ≫
          SectionRestrictions.coefficientCechTupleRestriction coefficientMap M U i j hji := by
      rw [coefficientCechTupleRowBasis_of_subset coefficientMap M U j k hkj]
      rfl
    _ = p ≫
        (SectionRestrictions.coefficientCechTupleRestriction coefficientMap M U j k hkj ≫
          SectionRestrictions.coefficientCechTupleRestriction coefficientMap M U i j hji) :=
      Category.assoc _ _ _
    _ = p ≫ SectionRestrictions.coefficientCechTupleRestriction coefficientMap M U i k
        (hkj.trans hji) := by
      rw [SectionRestrictions.coefficientCechTupleRestriction_comp]
    _ = coefficientCechTupleRowBasis coefficientMap M U i k := by
      rw [coefficientCechTupleRowBasis_of_subset
        coefficientMap M U i k (hkj.trans hji)]
      rfl

/-- 一条元组链定义了由限制映射组成的有限一行。 -/
noncomputable def coefficientCechTupleRow
    {X : Scheme.{u}} {R : Type u} [CommRing R] (coefficientMap : R →+* Γ(X, ⊤)) (M : X.Modules)
    {ι : Type u} (U : ι → X.Opens) {n m : ℕ}
    (i : Fin (n + 1) → ι) :
    FreeCech.TupleChains.CechTupleChain ι m →ₗ[ℤ]
      ((Intrinsic.CoefficientCechComplex.coefficientCechComplex coefficientMap M U).X m ⟶ Ordered.CoefficientCechTerms.coefficientCechFactor coefficientMap M U n i) :=
  by
    exact Finsupp.lsum ℤ fun j =>
      LinearMap.toSpanSingleton ℤ _
        (coefficientCechTupleRowBasis coefficientMap M U i j)

theorem coefficientCechTupleRow_single_of_subset
    {X : Scheme.{u}} {R : Type u} [CommRing R] (coefficientMap : R →+* Γ(X, ⊤)) (M : X.Modules)
    {ι : Type u} (U : ι → X.Opens) {n m : ℕ}
    (i : Fin (n + 1) → ι) (j : Fin (m + 1) → ι) (a : ℤ)
    (h : Set.range j ⊆ Set.range i) :
    coefficientCechTupleRow coefficientMap M U i (Finsupp.single j a) =
      a • (Pi.π (fun q : Fin (m + 1) → ι =>
          Ordered.CoefficientCechTerms.coefficientCechFactor coefficientMap M U m q) j ≫
        SectionRestrictions.coefficientCechTupleRestriction coefficientMap M U i j h) := by
  rw [coefficientCechTupleRow, Finsupp.lsum_single,
    LinearMap.toSpanSingleton_apply,
    coefficientCechTupleRowBasis_of_subset coefficientMap M U i j h]
  rfl

theorem coefficientCechTupleRow_single_of_not_subset
    {X : Scheme.{u}} {R : Type u} [CommRing R] (coefficientMap : R →+* Γ(X, ⊤)) (M : X.Modules)
    {ι : Type u} (U : ι → X.Opens) {n m : ℕ}
    (i : Fin (n + 1) → ι) (j : Fin (m + 1) → ι) (a : ℤ)
    (h : ¬Set.range j ⊆ Set.range i) :
    coefficientCechTupleRow coefficientMap M U i (Finsupp.single j a) = 0 := by
  rw [coefficientCechTupleRow, Finsupp.lsum_single,
    LinearMap.toSpanSingleton_apply,
    coefficientCechTupleRowBasis_of_not_subset coefficientMap M U i j h,
    smul_zero]

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.CechTuple.SectionRows
