import OAI.Algebra.Finitistic.Ordinary.OrdinaryBimodule
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.DFinsupp
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
noncomputable section
namespace LittleFinitistic.OrdinarySimulation
universe u v w

/-- 实际投射项的有限直和仍为投射模。 -/
theorem finitePi_projective {R : Type u} [Ring R] {ι : Type v} [Fintype ι]
    (V : ι → Type w) [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
    [∀ i, Module.Projective R (V i)] : Module.Projective R (∀ i, V i) :=
  Module.Projective.of_equiv (DFinsupp.linearEquivFunOnFintype (R := R) (M := V))

open CategoryTheory
variable {k B : Type u} [Field k] [Ring B] [Algebra k B]

/-- 真正的微分分次双模所对应的实际底层右 B-模复形。 -/
abbrev underlyingRightComplex (P : CochainComplex (ModuleCat.{u} (Enveloping k B)) ℤ) :
    CochainComplex (ModuleCat.{u} Bᵐᵒᵖ) ℤ :=
  ((ModuleCat.restrictScalars
    (Algebra.TensorProduct.includeRight (R := k) (A := B) (B := Bᵐᵒᵖ)).toRingHom).mapHomologicalComplex (.up ℤ)).obj P

theorem ordinaryO_right_projective (P : CochainComplex (ModuleCat.{u} (Enveloping k B)) ℤ)
    (a : ℤ) (l : ℕ)
    [∀ n, Module.Projective Bᵐᵒᵖ ((underlyingRightComplex P).X n)] :
    Module.Projective Bᵐᵒᵖ (BimoduleO P a l) := by
  let V : Fin (l+1) → Type u := fun i => (underlyingRightComplex P).X (a+(i.val:ℤ))
  have : Module.Projective Bᵐᵒᵖ (∀ i, V i) := finitePi_projective V
  exact Module.Projective.of_equiv (show (∀ i, V i) ≃ₗ[Bᵐᵒᵖ] BimoduleO P a l from LinearEquiv.refl _ _)
end LittleFinitistic.OrdinarySimulation

end

end OAI
