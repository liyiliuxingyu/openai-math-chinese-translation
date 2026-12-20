import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Relative.FiniteModuleFieldDetection
import Mathlib.RingTheory.Kaehler.TensorProduct
import Mathlib.RingTheory.Unramified.Basic
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 域值基变换判据 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.FieldBaseChangeCriterion

noncomputable section

/-! 若本质有限型代数的每次域值基变换都是形式非分歧的，则该代数形式非分歧。 -/

open scoped TensorProduct

universe u

theorem algebra_formallyUnramified_of_fieldBaseChanges
    (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] [Algebra.EssFiniteType R S]
    (h : ∀ (K : Type u) [Field K] [Algebra R K], Algebra.FormallyUnramified K (K ⊗[R] S)) :
    Algebra.FormallyUnramified R S := by
  constructor
  apply Relative.FiniteModuleFieldDetection.finiteAlgebraModule_subsingleton_of_fieldTensors R S Ω[S⁄R]
  intro K _ _
  let : Algebra S (K ⊗[R] S) := Algebra.TensorProduct.rightAlgebra
  have : Algebra.FormallyUnramified K (K ⊗[R] S) := h K
  exact (KaehlerDifferential.tensorKaehlerEquivBase R K S (K ⊗[R] S)).injective.subsingleton

theorem algebra_formallyUnramified_of_rightFieldBaseChanges
    (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] [Algebra.EssFiniteType R S]
    (h : ∀ (K : Type u) [Field K] [Algebra R K],
      letI : Algebra K (S ⊗[R] K) := Algebra.TensorProduct.rightAlgebra
      Algebra.FormallyUnramified K (S ⊗[R] K)) : Algebra.FormallyUnramified R S := by
  constructor
  apply Relative.FiniteModuleFieldDetection.finiteAlgebraModule_subsingleton_of_fieldTensors R S Ω[S⁄R]
  intro K _ _
  let : Algebra K (S ⊗[R] K) := Algebra.TensorProduct.rightAlgebra
  have : Algebra.FormallyUnramified K (S ⊗[R] K) := h K
  exact (KaehlerDifferential.tensorKaehlerEquivBase R K S (S ⊗[R] K)).injective.subsingleton

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.FieldBaseChangeCriterion
