import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Local.FirstCyclesFree
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 起始闭链模的分裂 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Local.FirstCyclesSplitting.LocalSectionLifting

noncomputable section

/-! 在局部环上，剩余域上的一阶上同调消失可使有限自由复形的零次核的嵌入分裂。 -/
open _root_.CategoryTheory
universe u

theorem firstCycles_inclusion_split_of_residue_exact
    {R : Type u} [CommRing R] [IsLocalRing R] (S : ShortComplex (ModuleCat.{u} R))
    [Module.Finite R S.X₁] [Module.Free R S.X₁]
    [Module.Finite R S.X₂] [Module.Free R S.X₂]
    [Module.Finite R S.X₃] [Module.Free R S.X₃]
    (hS : (HilbertConstruction.Module.BaseChangeComplex.LocalSectionLifting.moduleBaseChangeComplex R (IsLocalRing.ResidueField R) S).Exact) :
    ∃ r : S.X₁ →ₗ[R] S.f.hom.ker, r.comp S.f.hom.ker.subtype = LinearMap.id := by
  obtain ⟨P⟩ := MinimalShortComplex.LocalSectionLifting.exists_localMinimalShortComplex S
  have hf : P.complex.f.hom = 0 := P.first_zero_of_residue_cycles_lift
    (fun z hz => Residue.CycleLifting.lift_residue_cycle_of_exact S hS z hz)
  let e : P.complex.f.hom.ker ≃ₗ[R] P.complex.X₁ :=
    LinearEquiv.ofBijective P.complex.f.hom.ker.subtype
      ⟨Subtype.val_injective, fun x => ⟨⟨x, by
        change P.complex.f.hom x = 0
        rw [hf, LinearMap.zero_apply]⟩, rfl⟩⟩
  let c : S.f.hom.ker ≃ₗ[R] P.complex.X₁ :=
    (ShortComplexFirstCycles.LocalSectionLifting.shortComplexFirstCyclesEquiv P.equivalence P.hom_h₀ P.inv_h₀).trans e
  refine ⟨c.symm.toLinearMap.comp P.equivalence.hom.τ₁.hom, ?_⟩
  apply LinearMap.ext
  intro x
  change c.symm (c x) = x
  exact c.symm_apply_apply x

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Local.FirstCyclesSplitting.LocalSectionLifting
