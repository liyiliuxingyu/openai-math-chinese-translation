import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Minimal.ResidueSections
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 余循环的提升 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 在极小复形的第一个微分为零时，提升剩余域上的零次余循环。 -/

open _root_.CategoryTheory
open scoped TensorProduct

universe u

variable {R : Type u} [CommRing R] [IsLocalRing R]
    {S : ShortComplex (ModuleCat.{u} R)} (P : Local.MinimalShortComplex.LocalSectionLifting.LocalMinimalShortComplex S)

theorem Local.MinimalShortComplex.LocalSectionLifting.LocalMinimalShortComplex.lift_residue_first_cycle (ht : P.complex.f.hom = 0)
    (z : IsLocalRing.ResidueField R ⊗[R] S.X₁)
    (hz : S.f.hom.baseChange (IsLocalRing.ResidueField R) z = 0) :
    ∃ x : S.X₁, S.f x = 0 ∧ (1 : IsLocalRing.ResidueField R) ⊗ₜ[R] x = z := by
  let E := P.baseChangeFirstCyclesEquiv (IsLocalRing.ResidueField R)
  let z' : LinearMap.ker (Module.BaseChangeComplex.LocalSectionLifting.moduleBaseChangeComplex R (IsLocalRing.ResidueField R) S).f.hom := ⟨z, hz⟩
  have hsurj : Function.Surjective
      (TensorProduct.mk R (IsLocalRing.ResidueField R) P.complex.X₁ 1) :=
    TensorProduct.mk_surjective R P.complex.X₁ (IsLocalRing.ResidueField R)
      Ideal.Quotient.mk_surjective
  obtain ⟨y, hy⟩ := hsurj (E z').val
  refine ⟨P.equivalence.inv.τ₁ y, ?_, ?_⟩
  · have h := CategoryTheory.congr_fun P.equivalence.inv.comm₁₂ y
    change S.f (P.equivalence.inv.τ₁ y) = P.equivalence.inv.τ₂ (P.complex.f.hom y) at h
    rw [ht, LinearMap.zero_apply, map_zero] at h
    exact h
  · have hb := congrArg Subtype.val (E.symm_apply_apply z')
    change (P.equivalence.inv.τ₁.hom.baseChange (IsLocalRing.ResidueField R)) (E z').val = z at hb
    rw [← hy] at hb
    exact hb

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
