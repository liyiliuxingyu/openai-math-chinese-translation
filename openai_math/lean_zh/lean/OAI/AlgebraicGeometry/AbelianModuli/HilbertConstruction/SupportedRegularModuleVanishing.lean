import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Finite.ModuleSupportAnnihilation
import Mathlib.RingTheory.Regular.IsSMulRegular
import Mathlib.LinearAlgebra.TensorProduct.Basic
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 支撑在正则标量零点集上的模的消失性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.SupportedRegularModuleVanishing

noncomputable section

/-! 若有限生成模的支撑包含在一个正则标量的零点集中，则该模必为零。同一判据也适用于 Noether 环上平坦模的有限生成子模。 -/
universe u v
variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

theorem regular_power_smul_eq_zero {r : R} (hreg : IsSMulRegular M r)
    (n : ℕ) (x : M) (hx : r ^ n • x = 0) : x = 0 := by
  induction n with
  | zero => simpa only [pow_zero, one_smul] using hx
  | succ n ih =>
    apply ih
    apply hreg.right_eq_zero_of_smul
    simpa only [pow_succ', mul_smul] using hx

theorem finiteSupportedModule_subsingleton_of_regularElement
    [IsNoetherianRing R] [Module.Finite R M]
    (I : Ideal R) (hSupport : Module.support R M ⊆ PrimeSpectrum.zeroLocus (I : Set R))
    (r : R) (hr : r ∈ I) (hreg : IsSMulRegular M r) : Subsingleton M := by
  obtain ⟨n, hn⟩ := HilbertConstruction.Finite.ModuleSupportAnnihilation.finiteModule_support_subset_exists_power_annihilating I hSupport
  have hz (x : M) : x = 0 :=
    regular_power_smul_eq_zero hreg n x (hn (r ^ n) (Ideal.pow_mem_pow hr n) x)
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

theorem finiteFlatSubmodule_subsingleton_of_supported_regularElement
    [IsNoetherianRing R] [Module.Finite R M] [Module.Flat R M]
    (N : Submodule R M) (I : Ideal R)
    (hSupport : Module.support R N ⊆ PrimeSpectrum.zeroLocus (I : Set R))
    (r : R) (hr : r ∈ I) (hreg : IsSMulRegular R r) : Subsingleton N := by
  have hM : IsSMulRegular M r :=
    ((TensorProduct.rid R M).isSMulRegular_congr r).mp (hreg.lTensor M)
  exact finiteSupportedModule_subsingleton_of_regularElement I hSupport r hr (hM.submodule N r)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.SupportedRegularModuleVanishing
