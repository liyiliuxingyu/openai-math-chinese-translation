import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Integral.BasisLocalDualRelations
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 系数对偶上的作用 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.CoefficientDualAction

noncomputable section

/-! 在特化到几何模之前，先沿系数代数结构之间的等式
传输系数对偶上的作用数据。 -/

variable {O R V I : Type} [CommRing O] [CommRing R] [AddCommGroup V] [Module R V]
  (b : Module.Basis I ℤ O) (d : I → Module.End R V)

def CoefficientDualActionExists (C : Type) [CommRing C] (α : Algebra R C) : Prop :=
  letI := α
  letI : Module R C := Algebra.toModule
  ∃ τ : O →+* Module.End C (V →ₗ[R] C),
    ∀ i (ℓ : V →ₗ[R] C) v, ℓ (d i v) = (τ (b i) ℓ) v

theorem coefficientDualActionExists_transport {C : Type} [CommRing C]
    {α β : Algebra R C} (h : α = β) :
    CoefficientDualActionExists b d C α → CoefficientDualActionExists b d C β := by
  cases h
  exact id

theorem integralBasisActionRelations_of_coefficientDualActions [Module.IsReflexive R V]
    (h : ∀ (P : Ideal R) (_ : P.IsMaximal),
      CoefficientDualActionExists b d (Localization.AtPrime P) inferInstance) :
    Integral.BasisActionRelations.IntegralBasisActionRelations b d := by
  apply Integral.BasisLocalDualRelations.integralBasisActionRelations_of_localDualActions b d
  intro P hP
  exact h P hP

end

end OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.CoefficientDualAction
