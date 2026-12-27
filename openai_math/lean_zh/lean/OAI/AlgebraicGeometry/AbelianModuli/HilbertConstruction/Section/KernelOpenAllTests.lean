import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Finite.ProjectiveSectionKernelOpen
import Mathlib.AlgebraicGeometry.ResidueField
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 核的开集上的所有测试 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Section.KernelOpenAllTests

noncomputable section

/-! 由闭链完备性秩条件确定的开集对每个测试概形上的逐纤维完备性进行分类。
这是在几何域值点上进行测试的条件。要将此条件与希尔伯特族截面的完备性
等同起来，还须另作比较。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
universe u
variable {S : Scheme.{u}} {r : ℕ}
variable {M N : Type u} [AddCommGroup M] [Module Γ(S, ⊤) M]
variable [AddCommGroup N] [Module Γ(S, ⊤) N]
variable [Module.Finite Γ(S, ⊤) M] [Module.Projective Γ(S, ⊤) M]
variable [Module.Finite Γ(S, ⊤) N] [Module.Projective Γ(S, ⊤) N]
variable (s : (Fin r →₀ Γ(S, ⊤)) →ₗ[Γ(S, ⊤)] M) (d : M →ₗ[Γ(S, ⊤)] N) (h : d.comp s = 0)

def GeometricSectionKernelComplete {T : Scheme.{u}} (b : T ⟶ S) : Prop :=
  ∀ (K : Type u) [Field K] (q : Spec (.of K) ⟶ T),
    letI := (q ≫ b).appTop.hom.toAlgebra
    Function.Bijective (HilbertConstruction.Finite.ProjectiveSectionKernelOpen.baseChangedSectionKernelComparison s d h Γ(Spec (.of K), ⊤))

theorem finiteProjectiveSectionKernelOpen_all_tests {T : Scheme.{u}} (b : T ⟶ S) :
    GeometricSectionKernelComplete s d h b ↔
      Set.range b ⊆ (HilbertConstruction.Finite.ProjectiveSectionKernelOpen.finiteProjectiveSectionKernelOpen s d : Set S) := by
  constructor
  · intro hb
    rintro _ ⟨t, rfl⟩
    let q := T.fromSpecResidueField t
    let k : Spec (T.residueField t) := (⊥ : PrimeSpectrum (T.residueField t))
    have hk := ((HilbertConstruction.Finite.ProjectiveSectionKernelOpen.finiteProjectiveSectionKernelOpen_field_point s d h (q ≫ b)).mpr
      (hb (T.residueField t) q)) ⟨k, rfl⟩
    change b (T.fromSpecResidueField t k) ∈ HilbertConstruction.Finite.ProjectiveSectionKernelOpen.finiteProjectiveSectionKernelOpen s d at hk
    simpa only [Scheme.fromSpecResidueField_apply, SetLike.mem_coe] using hk
  · intro hb K _ q
    apply (HilbertConstruction.Finite.ProjectiveSectionKernelOpen.finiteProjectiveSectionKernelOpen_field_point s d h (q ≫ b)).mp
    rintro _ ⟨x, rfl⟩
    exact hb ⟨q x, rfl⟩

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Section.KernelOpenAllTests
