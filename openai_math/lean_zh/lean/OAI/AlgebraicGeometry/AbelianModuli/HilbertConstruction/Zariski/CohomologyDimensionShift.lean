import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Sheaf.CohomologyExact
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.UnderlyingAdditiveSheafExactness
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.CohomologyCoverMonomorphism
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 上同调的维数移位 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Zariski.CohomologyDimensionShift.ZariskiCohomology

noncomputable section

/-!
# 仿射情形维数移位中的单射步骤

本文件单独处理 Kempf 的仿射消失论证所用的
正合列步骤。给定概形上的模的短正合列，若
余核的 `n` 次上同调消失，或者到该上同调群的映射
是满射，则在 `n + 1` 次上同调上的诱导映射
是单射。证明使用底层阿贝尔群层的长正合列中
实际的连接映射。

第二个定理应用了在 `SchemeModuleCohomologyAffineCoverMono`
中真正构造出的仿射覆盖嵌入及余核，并已通过
检验。它有意保留了关于余核上同调的假设。
从局部零化性证明该假设，是仿射消失性中
余下的数学问题。

本文件中保留的长正合列和正合遗忘函子来自
AINTLIB，取自本文件头部指明了来源的
MazurTheorem 移植版本。
-/

universe u

open _root_.CategoryTheory Limits _root_.TopologicalSpace
open _root_.AlgebraicGeometry

/-- 在短正合列中，若第二个映射在 `n` 次上同调上为满射，
则第一个映射在 `n + 1` 次上同调上为单射。 -/
theorem cohomology_succ_map_injective_of_previous_surjective
    {X : Scheme.{u}} {S : ShortComplex X.Modules}
    (hS : S.ShortExact) (n : ℕ)
    (hsurjective : Function.Surjective
      ((Cohomology.ZariskiCohomology.zariskiFunctor X n).map S.g)) :
    Function.Injective ((Cohomology.ZariskiCohomology.zariskiFunctor X (n + 1)).map S.f) := by
  let Ssheaf := S.map (UnderlyingAdditiveSheafExactness.ModuleSheaf.toSheaf X)
  have hSsheaf : Ssheaf.ShortExact :=
    ShortComplex.ShortExact.map_of_exact hS
      (UnderlyingAdditiveSheafExactness.ModuleSheaf.toSheaf X)
  rw [injective_iff_map_eq_zero]
  intro c hc
  obtain ⟨x, hx⟩ := HilbertConstruction.Sheaf.CohomologyExact.SheafCohomologyExact.Cohomology.longSequence_exact₁_explicit
    hSsheaf n (n + 1) rfl c hc
  obtain ⟨y, hy⟩ := hsurjective x
  rw [← hx, ← hy]
  exact HilbertConstruction.Sheaf.CohomologyExact.SheafCohomologyExact.Cohomology.longSequence_comp_zero₃
    hSsheaf n (n + 1) rfl y

/-- 在短正合列中，若余核的 `n` 次上同调
至多含有一个元素，则第一个映射在 `n + 1` 次上同调上为单射。 -/
theorem cohomology_succ_map_injective_of_cokernel_subsingleton
    {X : Scheme.{u}} {S : ShortComplex X.Modules}
    (hS : S.ShortExact) (n : ℕ) [Subsingleton (Cohomology.ZariskiCohomology.H S.X₃ n)] :
    Function.Injective ((Cohomology.ZariskiCohomology.zariskiFunctor X (n + 1)).map S.f) := by
  let Ssheaf := S.map (UnderlyingAdditiveSheafExactness.ModuleSheaf.toSheaf X)
  have hSsheaf : Ssheaf.ShortExact :=
    ShortComplex.ShortExact.map_of_exact hS
      (UnderlyingAdditiveSheafExactness.ModuleSheaf.toSheaf X)
  let : Subsingleton (CategoryTheory.Sheaf.H Ssheaf.X₃ n) := by
    change Subsingleton (Cohomology.ZariskiCohomology.H S.X₃ n)
    infer_instance
  rw [injective_iff_map_eq_zero]
  intro c hc
  obtain ⟨x, hx⟩ := HilbertConstruction.Sheaf.CohomologyExact.SheafCohomologyExact.Cohomology.longSequence_exact₁_explicit
    hSsheaf n (n + 1) rfl c hc
  rw [← hx, Subsingleton.elim x 0, map_zero]
  rfl

/-- 只要仿射覆盖嵌入的实际余核的 `n` 次上同调消失，
该嵌入在 `n + 1` 次上同调上就是单射。 -/
theorem toAffineCoverModule_H_succ_injective_of_cokernel_subsingleton
    {R : CommRingCat.{u}} {I : Type u} (M : (Spec R).Modules)
    (U : I → (Spec R).Opens) (hU : IsOpenCover U) (n : ℕ)
    [Subsingleton (Cohomology.ZariskiCohomology.H (cokernel (Affine.CohomologyCoverModule.ZariskiCohomology.toAffineCoverModule M U)) n)] :
    Function.Injective
      ((Cohomology.ZariskiCohomology.zariskiFunctor (Spec R) (n + 1)).map
        (Affine.CohomologyCoverModule.ZariskiCohomology.toAffineCoverModule M U)) := by
  exact cohomology_succ_map_injective_of_cokernel_subsingleton
    (Affine.CohomologyCoverMonomorphism.ZariskiCohomology.affineCoverCokernel_shortExact M U hU) n

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Zariski.CohomologyDimensionShift.ZariskiCohomology
