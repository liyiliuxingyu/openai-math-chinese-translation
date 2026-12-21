import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Quotient.ModuleUnitKernel
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 模的幂零层次 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.NilpotentModuleLayer

noncomputable section

/-! 对于实际的仿射模，取到闭子概形的限制映射的核后，
使模为零的理想幂的指数减一。 -/

open _root_.CategoryTheory

universe u

theorem ideal_power_annihilates_ideal_multiple
    {R : Type u} [CommRing R] (M : ModuleCat.{u} R) (I : Ideal R) (n : ℕ)
    (h : I ^ (n + 1) ≤ Module.annihilator R M) :
    I ^ n ≤ Module.annihilator R ↥(I • (⊤ : Submodule R M)) := by
  intro r hr
  apply Module.mem_annihilator.mpr
  intro x
  apply Subtype.ext
  change r • x.val = 0
  refine Submodule.smul_induction_on x.property ?_ ?_
  · intro a ha m _
    rw [← mul_smul]
    apply Module.mem_annihilator.mp (h ?_) m
    rw [pow_succ]
    exact Ideal.mul_mem_mul hr ha
  · intro a b ha hb
    rw [smul_add, ha, hb, zero_add]

theorem quotientModule_unit_kernel_power_annihilates
    {R A : Type u} [CommRing R] [CommRing A]
    (f : R →+* A) (hf : Function.Surjective f) (M : ModuleCat.{u} R) (n : ℕ)
    (h : (RingHom.ker f) ^ (n + 1) ≤ Module.annihilator R M) :
    (RingHom.ker f) ^ n ≤ Module.annihilator R
      ((ModuleCat.extendRestrictScalarsAdj f).unit.app M).hom.ker := by
  rw [Quotient.ModuleUnitKernel.quotientModule_unit_kernel f hf M]
  exact ideal_power_annihilates_ideal_multiple M (RingHom.ker f) n h

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.NilpotentModuleLayer
