import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Local.CycleDetection
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 余循环的提升 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Residue.CycleLifting

noncomputable section

/-! 设局部环上的有限自由复形在剩余域上的一次上同调消没，则其在剩余域上的每个
零次余循环都能提升。 -/

open _root_.CategoryTheory
open scoped TensorProduct
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Local.CycleDetection.LocalSectionLifting

universe u

theorem lift_residue_cycle_of_exact
    {R : Type u} [CommRing R] [IsLocalRing R]
    (S : ShortComplex (ModuleCat.{u} R))
    [Module.Finite R S.X₁] [Module.Free R S.X₁]
    [Module.Finite R S.X₂] [Module.Free R S.X₂]
    [Module.Finite R S.X₃] [Module.Free R S.X₃]
    (hS : (HilbertConstruction.Module.BaseChangeComplex.LocalSectionLifting.moduleBaseChangeComplex R (IsLocalRing.ResidueField R) S).Exact)
    (z : IsLocalRing.ResidueField R ⊗[R] S.X₁)
    (hz : S.f.hom.baseChange (IsLocalRing.ResidueField R) z = 0) :
    ∃ x : S.X₁, S.f x = 0 ∧ (1 : IsLocalRing.ResidueField R) ⊗ₜ[R] x = z := by
  apply Local.CycleDetection.LocalSectionLifting.lift_cycle S (ModuleCat.of R (Fin 0 → R)) 0 (by simp) _ z hz
  intro w hw _
  exact (ShortComplex.moduleCat_exact_iff_ker_sub_range _).mp hS hw

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Residue.CycleLifting
