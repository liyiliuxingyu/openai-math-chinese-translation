import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Zariski.Cohomology
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.QuasicoherentEpimorphisms
import Mathlib.CategoryTheory.ObjectProperty.Kernels
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # Zariski 上同调的正合性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.ZariskiExactness.ZariskiCohomology

noncomputable section

universe u
open _root_.CategoryTheory Opposite _root_.TopologicalSpace _root_.AlgebraicGeometry
open _root_.CategoryTheory.Limits

/-- 由 Ext 定义的实际 `H⁰` 函子将 `Spec R` 上
拟凝聚模的满态射映为满的群同态。

这是 `moduleSpecGlobalSections_surjective_of_epi`
在上同调中经过核验的一项应用。 -/
theorem moduleSpecHZero_surjective_of_epi {R : CommRingCat.{u}}
    {M N : (Spec R).Modules} (f : M ⟶ N)
    [M.IsQuasicoherent] [N.IsQuasicoherent] [Epi f] :
    Function.Surjective ((Zariski.Cohomology.ZariskiCohomology.zariskiFunctor (Spec R) 0).map f) := by
  intro y
  obtain ⟨x, hx⟩ := QuasicoherentEpimorphisms.quasicoherent_spec_surjective_of_epi f
    (Zariski.Cohomology.ZariskiCohomology.hZeroEquivGlobalSections N y)
  let x' : Γ(M, ⊤) := x
  refine ⟨(Zariski.Cohomology.ZariskiCohomology.hZeroEquivGlobalSections M).symm x', ?_⟩
  apply (Zariski.Cohomology.ZariskiCohomology.hZeroEquivGlobalSections N).injective
  rw [← Zariski.Cohomology.ZariskiCohomology.hZeroEquivGlobalSections_naturality]
  exact (congrArg (f.app ⊤) ((Zariski.Cohomology.ZariskiCohomology.hZeroEquivGlobalSections M).apply_symm_apply x')).trans hx

/-- 仿射谱上拟凝聚模间
态射的余核是拟凝聚的。

证明先用左伴随的波浪号函子传递模的余核，
再通过余单位同构 `fromTildeΓ`
将映得的余核与概形模的余核作比较。 -/
theorem moduleSpec_isQuasicoherent_cokernel {R : CommRingCat.{u}}
    {M N : (Spec R).Modules} (f : M ⟶ N)
    [M.IsQuasicoherent] [N.IsQuasicoherent] :
    (cokernel f).IsQuasicoherent := by
  let g := moduleSpecΓFunctor.map f
  have : IsIso M.fromTildeΓ := inferInstance
  have : IsIso N.fromTildeΓ := inferInstance
  let eM := asIso M.fromTildeΓ
  let eN := asIso N.fromTildeΓ
  have hnat :
      tilde.map (moduleSpecΓFunctor.map f) ≫ N.fromTildeΓ =
        M.fromTildeΓ ≫ f := by
    exact Scheme.Modules.fromTildeΓNatTrans.naturality f
  let e₁ : tilde (cokernel g) ≅ cokernel (tilde.map g) := by
    exact PreservesCokernel.iso (tilde.functor R) g
  let e₂ : cokernel (tilde.map g) ≅ cokernel f :=
    cokernel.mapIso _ _ eM eN (by
      change tilde.map g ≫ N.fromTildeΓ = M.fromTildeΓ ≫ f
      simpa [g] using hnat)
  have hsource : (tilde (cokernel g)).IsQuasicoherent := inferInstance
  exact (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).prop_of_iso
    (e₁ ≪≫ e₂) hsource

/-- 仿射谱上拟凝聚模的余核投影
在由 Ext 定义的 `H⁰` 上诱导的映射是满射。

这是 `moduleSpec_isQuasicoherent_cokernel`
在上同调中经过核验的一项应用。 -/
theorem moduleSpecHZero_surjective_cokernel_pi {R : CommRingCat.{u}}
    {M N : (Spec R).Modules} (f : M ⟶ N)
    [M.IsQuasicoherent] [N.IsQuasicoherent] :
    Function.Surjective
      ((Zariski.Cohomology.ZariskiCohomology.zariskiFunctor (Spec R) 0).map (cokernel.π f)) := by
  let : (cokernel f).IsQuasicoherent :=
    moduleSpec_isQuasicoherent_cokernel f
  exact moduleSpecHZero_surjective_of_epi (cokernel.π f)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.ZariskiExactness.ZariskiCohomology
