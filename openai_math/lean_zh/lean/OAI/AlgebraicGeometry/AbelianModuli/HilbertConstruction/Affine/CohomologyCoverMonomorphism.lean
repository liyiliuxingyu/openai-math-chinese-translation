import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.CohomologyCoverModule
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 到上同调覆盖模的单态射 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.CohomologyCoverMonomorphism.ZariskiCohomology

noncomputable section

/-!
# 到仿射覆盖模的单态射

给定仿射谱的一族开覆盖，本文件证明，由伴随的单位态射
给出的、到各限制模的正向像之积的映射
是单态射。证明逐个开集考察截面。若一个截面的像为零，
则它在覆盖的每个成员上的限制均为零，因而由层条件
知该截面本身为零。

最后关于短正合性的声明已通过检查，其中用到了上述
单态射接口。利用在
`SchemeModuleCohomologyAffineCover` 中构造的拟凝聚余核
进行 Kempf 维数移位时，使用的正是这个正合列。

此论证已与 AINTLIB 的
`ForMathlib/AffineVanishing.lean` 交叉核对。这里的实现
基于本仓库锁定的确切 Mathlib 版本独立推导而得。
-/

universe u

open _root_.CategoryTheory Limits Opposite _root_.TopologicalSpace
open _root_.AlgebraicGeometry

private theorem toAffineCoverModule_app_injective
    {R : CommRingCat.{u}} {I : Type u} (M : (Spec R).Modules)
    (U : I → (Spec R).Opens) (hU : IsOpenCover U) (W : (Spec R).Opens) :
    Function.Injective ((CohomologyCoverModule.ZariskiCohomology.toAffineCoverModule M U).app W) := by
  rw [injective_iff_map_eq_zero]
  intro s hs
  refine TopCat.Presheaf.IsSheaf.section_ext M.isSheaf fun x hx ↦ ?_
  obtain ⟨i, hi⟩ := hU.exists_mem x
  refine ⟨W ⊓ U i, inf_le_left, ⟨by simpa using ⟨hx, hi⟩, ?_⟩⟩
  rw [map_zero]
  have hzero :
      ((Scheme.Modules.restrictAdjunction (U i).ι).unit.app M).app W s = 0 := by
    rw [← CohomologyCoverModule.ZariskiCohomology.toAffineCoverModule_comp_pi M U i]
    change
      (Pi.π (fun i ↦
        (Scheme.Modules.restrictFunctor (U i).ι ⋙
          Scheme.Modules.pushforward (U i).ι).obj M) i).app W
        ((CohomologyCoverModule.ZariskiCohomology.toAffineCoverModule M U).app W s) = 0
    rw [hs]
    exact map_zero _
  rw [Scheme.Modules.restrictAdjunction_unit_app_app] at hzero
  have hle : W ⊓ U i ≤ (U i).ι ''ᵁ ((U i).ι ⁻¹ᵁ W) := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf,
      Scheme.Opens.opensRange_ι]
    simpa only [inf_comm] using (le_refl (W ⊓ U i))
  have harrow :
      (homOfLE ((U i).ι.image_preimage_le W)).op ≫
          (homOfLE hle).op =
        (homOfLE inf_le_left).op :=
    Subsingleton.elim _ _
  calc
    M.presheaf.map (homOfLE inf_le_left).op s =
        M.presheaf.map
          ((homOfLE ((U i).ι.image_preimage_le W)).op ≫
            (homOfLE hle).op) s := by
      rw [harrow]
    _ = M.presheaf.map (homOfLE hle).op
        (M.presheaf.map
          (homOfLE ((U i).ι.image_preimage_le W)).op s) := by
      rw [Functor.map_comp]
      rfl
    _ = M.presheaf.map (homOfLE hle).op 0 := by
      exact congrArg
        (fun z ↦ M.presheaf.map (homOfLE hle).op z) hzero
    _ = 0 := by
      rw [map_zero]

/-- 若这些开集覆盖整个仿射谱，则由伴随单位给出的、到各限制模
的正向像之积的映射是单态射。 -/
theorem toAffineCoverModule_mono {R : CommRingCat.{u}}
    {I : Type u} (M : (Spec R).Modules) (U : I → (Spec R).Opens)
    (hU : IsOpenCover U) : Mono (CohomologyCoverModule.ZariskiCohomology.toAffineCoverModule M U) := by
  have hmono : Mono ((Scheme.Modules.toPresheafOfModules (Spec R)).map
      (CohomologyCoverModule.ZariskiCohomology.toAffineCoverModule M U)) := by
    apply PresheafOfModules.mono_of_injective
    intro W
    exact toAffineCoverModule_app_injective M U hU W.unop
  exact Functor.mono_of_mono_map
    (Scheme.Modules.toPresheafOfModules (Spec R)) hmono

/-- 覆盖嵌入及其在环境范畴中的余核构成短正合列。
这是在维数移位中对 `toAffineCoverModule_mono` 的应用。 -/
theorem affineCoverCokernel_shortExact {R : CommRingCat.{u}}
    {I : Type u} (M : (Spec R).Modules) (U : I → (Spec R).Opens)
    (hU : IsOpenCover U) :
    (ShortComplex.mk (CohomologyCoverModule.ZariskiCohomology.toAffineCoverModule M U)
      (cokernel.π (CohomologyCoverModule.ZariskiCohomology.toAffineCoverModule M U))
      (cokernel.condition (CohomologyCoverModule.ZariskiCohomology.toAffineCoverModule M U))).ShortExact := by
  let : Mono (CohomologyCoverModule.ZariskiCohomology.toAffineCoverModule M U) :=
    toAffineCoverModule_mono M U hU
  exact ShortComplex.ShortExact.mk
    (ShortComplex.cokernelSequence_exact (CohomologyCoverModule.ZariskiCohomology.toAffineCoverModule M U))

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.CohomologyCoverMonomorphism.ZariskiCohomology
