module
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
public import Mathlib.AlgebraicGeometry.Morphisms.SmoothFiber

/-! # 光滑纤维的代数 -/

public section

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.SmoothFiberAlgebra

noncomputable section

/-! 实际概形纤维的光滑性蕴含其显式剩余域张量代数的光滑性。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

theorem algebraFiber_smooth_of_specFiber
    {C A : Type u} [CommRing C] [CommRing A] [Algebra C A]
    (p : PrimeSpectrum C)
    [Smooth ((Spec.map (CommRingCat.ofHom (algebraMap C A))).fiberToSpecResidueField p)] :
    Algebra.Smooth p.asIdeal.ResidueField (p.asIdeal.Fiber A) := by
  have : MorphismProperty.IsStableUnderBaseChange (@Smooth.{u}) := smooth_isStableUnderBaseChange
  have : MorphismProperty.RespectsIso (@Smooth.{u}) := MorphismProperty.IsStableUnderBaseChange.respectsIso
  have h := (MorphismProperty.arrow_mk_iso_iff (P := @Smooth.{u})
    (Spec.fiberToSpecResidueFieldIso C A p)).mp
      (inferInstanceAs (Smooth ((Spec.map (CommRingCat.ofHom (algebraMap C A))).fiberToSpecResidueField p)))
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)] at h
  exact RingHom.smooth_algebraMap.mp h

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.SmoothFiberAlgebra
