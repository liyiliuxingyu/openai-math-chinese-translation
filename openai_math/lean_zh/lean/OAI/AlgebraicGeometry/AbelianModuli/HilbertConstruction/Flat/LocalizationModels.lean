import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Flat.TensorIsoDescent
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.RingTheory.Smooth.Basic
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 局部化模型 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Flat.LocalizationModels

noncomputable section

/-! 平坦有限型模型在主开集上的局部化仍然平坦且为有限型。 -/

open TensorProduct

universe u

variable {C A : Type u} [CommRing C] [CommRing A] [Algebra C A]

theorem localizationAway_flat_overBase [Module.Flat C A] (a : A) :
    Module.Flat C (Localization.Away a) := Module.Flat.trans C A (Localization.Away a)

theorem localizationAway_finiteType_overBase [Algebra.FiniteType C A] (a : A) :
    Algebra.FiniteType C (Localization.Away a) := by
  have : Algebra.FinitePresentation A (Localization.Away a) := IsLocalization.Away.finitePresentation a
  exact Algebra.FiniteType.trans (S := A) (inferInstanceAs (Algebra.FiniteType C A))
    (inferInstanceAs (Algebra.FiniteType A (Localization.Away a)))

def principalModelBaseChangeIso (R : Type u) [CommRing R] [Algebra C R] (a : A) :
    R ⊗[C] Localization.Away a ≃ₐ[R] Localization.Away ((1 : R) ⊗ₜ[C] a) :=
  IsLocalization.Away.tensorProductEquivTMulRight C R a (Localization.Away a)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Flat.LocalizationModels
