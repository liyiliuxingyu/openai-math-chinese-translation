import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Family.IsoLabels
import OAI.RepresentationTheory.Theta.Geometric.CountableKernelCharts
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 坐标图覆盖 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily

noncomputable section

/-! 可数多个全纯坐标图覆盖参照球上所有满足下列条件的点，
即该点的阿贝尔纤维出现在一个给定的实际相容族坐标图中。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped Classical _root_.CategoryTheory.MonObj

open OAI.RepresentationTheory.Theta.Geometric.CountableKernelCharts

variable {E : Type} [Field E] [NumberField E] [NumberField.IsCMField E]
    {S : Over Foundations.Scheme.ProjectiveSpace.complexBase} {g N : ℕ} {δ : Fin g → ℕ}
    {A : HilbertConstruction.PolarizationData.PolarizedAbelianWithFullLevel g δ N S.left}
    {ρ : ActionData.IntegralAction (NumberField.RingOfIntegers E) A.abelian}
    {x : ComplexPoints.Analytic.SchemePointHomeomorphs.schemeComplexPoints S} {C : PELModuli.CMPoints.IntrinsicFamilyCharts.NativeFamilyCharts A.abelian x}
    {F : RepresentationTheory.Theta.Geometric.Intrinsic.FamilyFrames.NativeFamilyPeriodFrame C}

variable (H : Intrinsic.HolomorphicTransport.NativeFamilyHolomorphicTransport A ρ F)
    {s : ℕ} (P : Datum.RankThreePELDatum E s) (hP : P.IsAdmissible)

theorem Intrinsic.HolomorphicTransport.NativeFamilyHolomorphicTransport.exists_countable_reference_iso_charts :
    ∃ I : Type, Countable I ∧ ∃ (O : I → Set (RepresentationTheory.Theta.Geometric.Intrinsic.FamilyFrames.FamilyChartBase C))
      (period : I → RepresentationTheory.Theta.Geometric.Intrinsic.FamilyFrames.FamilyChartBase C → Geometry.ComplexBall.PrescribedSignsB.BallChart),
      (∀ i, IsOpen (O i) ∧ O i ⊆ H.compatible.neighborhood ∧ DifferentiableOn ℂ (period i) (O i)) ∧
      ∀ (y : P.domain) (R : Reference.Fiber.ReferenceAnalyticFiber P y) (M : Reference.AlgebraicModel.ReferenceAlgebraicModel R hP)
        (z : H.compatible.neighborhood)
        (e : M.abelian.toOver ≅ (RepresentationTheory.Theta.Geometric.PolarizedCanonicalForm.polarizedFamilyPresentation A (RepresentationTheory.Theta.Geometric.Intrinsic.FamilyFrames.familyChartParameter C z)).variety.toOver),
        IsMonHom e.hom → ∃ i, z.val ∈ O i ∧ period i z.val = y.val := by
  have hex (t : Intrinsic.HolomorphicTransport.NativeFamilyHolomorphicTransport.RationalReferenceLabel (E := E) (A := A) (C := C)) :=
    RepresentationTheory.Theta.Geometric.CountableKernelCharts.exists_countable_kernel_coordinate_charts (H.referenceMarkedMatrix P hP t)
      H.compatible.neighborhood H.compatible.isOpen (H.referenceMarkedMatrix_holomorphic P hP t)
  choose I hI O period hO hcover using hex
  let (t : Intrinsic.HolomorphicTransport.NativeFamilyHolomorphicTransport.RationalReferenceLabel (E := E) (A := A) (C := C)) : Countable (I t) := hI t
  let J := Σ t : Intrinsic.HolomorphicTransport.NativeFamilyHolomorphicTransport.RationalReferenceLabel (E := E) (A := A) (C := C), I t
  refine ⟨J, inferInstance, fun i => O i.1 i.2, fun i => period i.1 i.2,
    fun i => hO i.1 i.2, ?_⟩
  intro y R M z e he
  let : IsMonHom e.hom := he
  let t := H.referenceIsoLabel M z e
  obtain ⟨i, hzi, hip⟩ := hcover t z.val z.property y.val (H.referenceIsoLabel_kernel M z e)
  exact ⟨⟨t, i⟩, hzi, hip⟩

end

end OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily
