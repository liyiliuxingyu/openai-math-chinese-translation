import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Local.MinimalDifferential
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 微分的标准形 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Local.DifferentialNormalForm.LocalSectionLifting

noncomputable section

/-! 局部环上有限自由模之间的映射存在极小形式。 -/

universe u

variable {R : Type u} [CommRing R] [IsLocalRing R]

theorem exists_localMinimalDifferential_of_finrank (n : ℕ) :
    ∀ (M N : ModuleCat.{u} R) [Module.Finite R M] [Module.Free R M]
      [Module.Finite R N] [Module.Free R N],
      Module.finrank R M = n → ∀ f : M →ₗ[R] N, Nonempty (MinimalDifferential.LocalSectionLifting.LocalMinimalDifferential f) := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro M N hMF hMFree hNF hNFree hn f
    by_cases hf : f.baseChange (IsLocalRing.ResidueField R) = 0
    · exact ⟨MinimalDifferential.LocalSectionLifting.localMinimalDifferentialOfResidueZero f hf⟩
    obtain ⟨i, j, eM, eN, g, d, hd⟩ := GaussianStep.LocalSectionLifting.exists_gaussian_step_of_residue_ne_zero
      (Module.finBasis R M) (Module.finBasis R N) f hf
    let M₁ : ModuleCat.{u} R := ModuleCat.of R ({l : Fin (Module.finrank R M) // l ≠ i} → R)
    let N₁ : ModuleCat.{u} R := ModuleCat.of R ({l : Fin (Module.finrank R N) // l ≠ j} → R)
    have hlt : Module.finrank R M₁ < n := by
      change Module.finrank R ({l : Fin (Module.finrank R M) // l ≠ i} → R) < n
      rw [Module.finrank_fintype_fun_eq_card]
      have hc := Fintype.card_subtype_lt (p := fun l : Fin (Module.finrank R M) => l ≠ i)
        (x := i) (not_not.mpr rfl)
      simpa only [Fintype.card_fin, hn] using hc
    obtain ⟨P⟩ := ih (Module.finrank R M₁) hlt M₁ N₁ rfl g
    exact ⟨MinimalDifferential.LocalSectionLifting.localMinimalDifferentialStep (M₁ := M₁) (N₁ := N₁) f g eM eN d hd P⟩

theorem exists_localMinimalDifferential (M N : ModuleCat.{u} R)
    [Module.Finite R M] [Module.Free R M] [Module.Finite R N] [Module.Free R N]
    (f : M →ₗ[R] N) : Nonempty (MinimalDifferential.LocalSectionLifting.LocalMinimalDifferential f) :=
  exists_localMinimalDifferential_of_finrank (Module.finrank R M) M N rfl f

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Local.DifferentialNormalForm.LocalSectionLifting
