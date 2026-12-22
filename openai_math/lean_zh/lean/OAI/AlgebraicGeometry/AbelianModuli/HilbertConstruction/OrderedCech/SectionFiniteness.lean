import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.OrderedCech.AugmentationInjectivity
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Cochain.ZeroKernel
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 截面的有限性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.OrderedCech.SectionFiniteness

noncomputable section

/-! 在诺特系数环上，零次 Čech 上同调的有限性蕴含整体截面的有限性。 -/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry Opposite

universe u

variable {X : Scheme.{u}} {R : Type u} [CommRing R] [IsNoetherianRing R]
    (c : R →+* Γ(X, ⊤)) (M : X.Modules) {ι : Type u} [LinearOrder ι] (U : ι → X.Opens)

theorem coefficient_sections_finite_of_cech (hU : ∀ x : X, ∃ i, x ∈ U i)
    [Module.Finite R ((Ordered.CoefficientCechComplex.orderedCoefficientCechComplex c M U).homology 0)] :
    Module.Finite R ((Coefficient.ModulePresheaf.coefficientModulePresheaf c M).obj (op ⊤)) := by
  have : Module.Finite R ((Ordered.CoefficientCechComplex.orderedCoefficientCechComplex c M U).d 0 1).hom.ker :=
    Module.Finite.equiv (Cochain.ZeroKernel.cochainZeroHomologyKernelEquiv (Ordered.CoefficientCechComplex.orderedCoefficientCechComplex c M U))
  exact Module.Finite.of_injective (Augmentation.orderedCechSectionToCycles c M U)
    (AugmentationInjectivity.orderedCechSectionToCycles_injective c M U hU)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.OrderedCech.SectionFiniteness
