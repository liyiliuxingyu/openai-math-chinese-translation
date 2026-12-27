import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.FiberFlatCriterion
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 余循环的 Nakayama 引理 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Residue.CyclesNakayama.LocalSectionLifting

noncomputable section

/-! 若有限模由可提升的剩余域上的余循环生成，则其微分为零。 -/

open scoped TensorProduct

variable {R M N : Type*} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup N] [Module R N]

theorem linearMap_eq_zero_of_residue_cycles_lift (f : M →ₗ[R] N)
    (h : ∀ z : IsLocalRing.ResidueField R ⊗[R] M,
      ∃ x : M, f x = 0 ∧ (1 : IsLocalRing.ResidueField R) ⊗ₜ[R] x = z) : f = 0 := by
  have hself : IsLocalHom (algebraMap R R) := ⟨fun _ h ↦ h⟩
  have hs : Function.Surjective (LinearMap.ker f).subtype := by
    apply FiberFlatCriterion.LocalSectionLifting.surjective_of_residueField_tensor (R := R) (A := R) (LinearMap.ker f).subtype
    intro z
    obtain ⟨x, hx, hz⟩ := h z
    exact ⟨(1 : IsLocalRing.ResidueField R) ⊗ₜ[R] (⟨x, hx⟩ : LinearMap.ker f), hz⟩
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := hs x
  exact y.property

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Residue.CyclesNakayama.LocalSectionLifting
