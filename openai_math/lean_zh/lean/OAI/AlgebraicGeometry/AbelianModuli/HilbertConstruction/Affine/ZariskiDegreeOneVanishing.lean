import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.FiniteCohomologyKillingCover
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Zariski.CohomologyDimensionShift
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 一阶 Zariski 上同调消失 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.ZariskiDegreeOneVanishing.ZariskiCohomology

noncomputable section

/-!
# 仿射概形上拟凝聚模的一阶无环性

本文件证明，仿射谱上拟凝聚概形模的
实际一阶 Zariski 上同调（由 Ext 定义）消失。给定一个类，
`schemeHOne_finiteAffineKillingCover` 构造一个有限仿射覆盖，
使相应的实际覆盖模映射将该类映为零。
由拟凝聚性，余核投影在实际的 `H⁰` 上是满射，
因此由长正合列，该覆盖模映射在实际的 `H¹` 上是单射。故该类为零。

这是本项目中第一个正次数的仿射消失定理。
更高次数的情形仍需迭代地局部消去上同调类并作维数平移，
此处未对更高次数作出断言。
-/

universe u

open _root_.CategoryTheory Limits _root_.TopologicalSpace
open _root_.AlgebraicGeometry

/-- 给定仿射谱的有限仿射开覆盖，
到各限制的直像
之积的实际映射在拟凝聚概形模的实际 `H¹` 上是单射。 -/
theorem toAffineCoverModule_HOne_injective
    {R : CommRingCat.{u}} {I : Type u} [Finite I]
    (M : (Spec R).Modules) [M.IsQuasicoherent]
    (U : I → (Spec R).Opens) (hU : IsOpenCover U)
    [∀ i, IsAffine (U i)] :
    Function.Injective
      ((Zariski.Cohomology.ZariskiCohomology.zariskiFunctor (Spec R) 1).map
        (CohomologyCoverModule.ZariskiCohomology.toAffineCoverModule M U)) := by
  let : (CohomologyCoverModule.ZariskiCohomology.affineCoverModule M U).IsQuasicoherent :=
    CohomologyCoverModule.ZariskiCohomology.affineCoverModule_isQuasicoherent M U
  have hsurjective : Function.Surjective
      ((Zariski.Cohomology.ZariskiCohomology.zariskiFunctor (Spec R) 0).map
        (cokernel.π (CohomologyCoverModule.ZariskiCohomology.toAffineCoverModule M U))) :=
    ZariskiExactness.ZariskiCohomology.moduleSpecHZero_surjective_cokernel_pi
      (CohomologyCoverModule.ZariskiCohomology.toAffineCoverModule M U)
  exact Zariski.CohomologyDimensionShift.ZariskiCohomology.cohomology_succ_map_injective_of_previous_surjective
    (CohomologyCoverMonomorphism.ZariskiCohomology.affineCoverCokernel_shortExact M U hU) 0 hsurjective

/-- 仿射谱上拟凝聚概形模的实际 `H¹`
（由 Ext 定义）至多有一个元素。 -/
theorem moduleSpecHOne_subsingleton
    {R : CommRingCat.{u}} (M : (Spec R).Modules)
    [M.IsQuasicoherent] : Subsingleton (Zariski.Cohomology.ZariskiCohomology.H M 1) := by
  refine subsingleton_of_forall_eq 0 fun c ↦ ?_
  obtain ⟨I, U, hfinite, hcover, haffine, _, hkilled⟩ :=
    FiniteCohomologyKillingCover.ZariskiCohomology.LocalKilling.schemeHOne_finiteAffineKillingCover M c
  let : Finite I := hfinite
  let (i : I) : IsAffine (U i) := haffine i
  apply toAffineCoverModule_HOne_injective M U hcover
  rw [hkilled, map_zero]

/-- 仿射谱上拟凝聚概形模的每个由 Ext 定义的
实际一阶上同调类均为零。 -/
theorem moduleSpecHOne_eq_zero
    {R : CommRingCat.{u}} (M : (Spec R).Modules)
    [M.IsQuasicoherent] (c : Zariski.Cohomology.ZariskiCohomology.H M 1) : c = 0 := by
  let : Subsingleton (Zariski.Cohomology.ZariskiCohomology.H M 1) := moduleSpecHOne_subsingleton M
  exact Subsingleton.elim _ _

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.ZariskiDegreeOneVanishing.ZariskiCohomology
