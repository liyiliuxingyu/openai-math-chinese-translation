import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.AcyclicResolutionDimensionShift
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 消解的闭链映射 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ResolutionCycleMaps.IntrinsicCech

noncomputable section

/-! 增广消解之间的映射诱导相应闭链序列之间的映射。当中间项无环时，
连接同构与这些实际映射相容。 -/
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.TopologicalSpace
universe u
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Sheaf.CohomologyExact.SheafCohomologyExact.Cohomology
variable {X : TopCat.{u}}
    {K L : CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} X) ℕ}

/-- 在一个正次数处、由两侧微分组成的短复形之间的映射。 -/
def resolutionDifferentialShortComplexMap (ψ : K ⟶ L) (n : ℕ) :
    AcyclicSheafResolution.IntrinsicCech.resolutionDifferentialShortComplex K n ⟶ AcyclicSheafResolution.IntrinsicCech.resolutionDifferentialShortComplex L n where
  τ₁ := ψ.f n
  τ₂ := ψ.f (n + 1)
  τ₃ := ψ.f (n + 2)
  comm₁₂ := ψ.comm n (n + 1)
  comm₂₃ := ψ.comm (n + 1) (n + 2)

def initialResolutionCycleSequenceMap
    {F G : TopCat.Sheaf AddCommGrpCat.{u} X}
    (eK : F ⟶ K.X 0) (wK : eK ≫ K.d 0 1 = 0)
    (eL : G ⟶ L.X 0) (wL : eL ≫ L.d 0 1 = 0)
    (f : F ⟶ G) (ψ : K ⟶ L) (h : f ≫ eL = eK ≫ ψ.f 0) :
    AcyclicSheafResolution.IntrinsicCech.initialResolutionCycleSequence K eK wK ⟶ AcyclicSheafResolution.IntrinsicCech.initialResolutionCycleSequence L eL wL where
  τ₁ := f
  τ₂ := ψ.f 0
  τ₃ := ShortComplex.cyclesMap (resolutionDifferentialShortComplexMap ψ 0)
  comm₁₂ := h
  comm₂₃ := (ShortComplex.toCycles_naturality
    (resolutionDifferentialShortComplexMap ψ 0)).symm

def successiveResolutionCycleSequenceMap (ψ : K ⟶ L) (n : ℕ) :
    AcyclicSheafResolution.IntrinsicCech.successiveResolutionCycleSequence K n ⟶ AcyclicSheafResolution.IntrinsicCech.successiveResolutionCycleSequence L n where
  τ₁ := ShortComplex.cyclesMap (resolutionDifferentialShortComplexMap ψ n)
  τ₂ := ψ.f (n + 1)
  τ₃ := ShortComplex.cyclesMap (resolutionDifferentialShortComplexMap ψ (n + 1))
  comm₁₂ := ShortComplex.cyclesMap_i (resolutionDifferentialShortComplexMap ψ n)
  comm₂₃ := (ShortComplex.toCycles_naturality
    (resolutionDifferentialShortComplexMap ψ (n + 1))).symm

/-- 中间项无环时的同构就是连接映射，故关于底层短正合列的
每个态射都是自然的。 -/
theorem acyclicMiddleCohomologyShift_naturality
    {S T : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} X)}
    (hS : S.ShortExact) (hT : T.ShortExact) (φ : S ⟶ T) (n : ℕ)
    (hS₀ : Subsingleton (CategoryTheory.Sheaf.H S.X₂ n))
    (hS₁ : Subsingleton (CategoryTheory.Sheaf.H S.X₂ (n + 1)))
    (hT₀ : Subsingleton (CategoryTheory.Sheaf.H T.X₂ n))
    (hT₁ : Subsingleton (CategoryTheory.Sheaf.H T.X₂ (n + 1)))
    (x : CategoryTheory.Sheaf.H S.X₃ n) :
    AcyclicResolutionDimensionShift.IntrinsicCech.acyclicMiddleCohomologyShift hT n hT₀ hT₁ (CategoryTheory.Sheaf.H.map φ.τ₃ n x) =
      CategoryTheory.Sheaf.H.map φ.τ₁ (n + 1)
        (AcyclicResolutionDimensionShift.IntrinsicCech.acyclicMiddleCohomologyShift hS n hS₀ hS₁ x) := by
  exact HilbertConstruction.Sheaf.CohomologyExact.SheafCohomologyExact.Cohomology.δ_naturality n (n + 1) rfl hS hT φ x

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ResolutionCycleMaps.IntrinsicCech
