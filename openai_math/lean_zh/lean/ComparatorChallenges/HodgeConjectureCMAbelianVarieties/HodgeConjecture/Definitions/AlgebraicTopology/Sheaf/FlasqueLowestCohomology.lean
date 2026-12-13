/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import HodgeConjecture.Mathlib.Algebra.Homology.Notation

import HodgeConjecture.Definitions.AlgebraicTopology.Sheaf.CohomologySection
import HodgeConjecture.Lemmas.AlgebraicTopology.Sheaf.FlasqueLowerVanishing
import HodgeConjecture.Lemmas.AlgebraicTopology.Sheaf.FlasqueCokernel

namespace OAI.AlgebraicTopology.Sheaf.FlasqueLowestCohomology

open _root_.TopCat
open _root_.TopCat.Sheaf

/-!
# 松层复形的最低次上同调比较

设层复形下有界，各项均为松层，且低于 `n` 次的上同调层均为零。
对任意开集 `U`，从截面复形的上同调到 `n` 次上同调层的截面的典范映射
是同构，可表示为借助层化的单位与余单位得到的比较映射。
证明的关键在于 `n` 次上同调预层本身已是层。由低次消失性推出
前面各次的循环层均为松层，进而推出余核得到保持。
-/

noncomputable section

open _root_.CategoryTheory Limits _root_.TopologicalSpace Opposite _root_.HomologicalComplex

universe u

section
namespace TopCat
open _root_.TopCat

variable (X : TopCat.{u}) (K : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℤ)

/-- 设 `X` 为拓扑空间，`K` 为 `X` 上以整数为指标的
阿贝尔群层的上链复形。给定整数 `n`，将微分视为 `K^{n-1} → Z^n(K)`，
则其核典范同构于前一次的循环层 `Z^{n-1}(K) = ker(d^{n-1})`。 -/
def kernelBoundaryToCyclesIso (n : ℤ) :
    kernel (K.sc n).toCycles ≅ K.cycles ((ℤᵘᵖ).prev n) :=
  letI p := (ℤᵘᵖ).prev n
  letI hp : p = n - 1 := (ℤᵘᵖ).prev_eq' (ComplexShape.up_mk _ _ (by omega))
  letI hnext : (ℤᵘᵖ).next p = n :=
    (ℤᵘᵖ).next_eq' (ComplexShape.up_mk _ _ (by rw [hp]; omega))
  (kernelCompMono (K.sc n).toCycles (K.sc n).iCycles).symm ≪≫
    kernelIsoOfEq (K.sc n).toCycles_i ≪≫
    IsLimit.conePointUniqueUpToIso (kernelIsKernel (K.sc n).f) (K.cyclesIsKernel p n hnext)

/-- 在上同调可能首次非零的次数，遗忘函子
保持这个短复形的左同调。 -/
theorem forget_preservesLeftHomologyOf_lowest (N n : ℤ) [K.IsStrictlyGE N]
    (hK : ∀ j, j < n → IsZero (K.homology j)) (hflasque : ∀ j, (K.X j).IsFlasque) :
    (forget AddCommGrpCat.{u} X).PreservesLeftHomologyOf (K.sc n) := by
  let F := forget AddCommGrpCat.{u} X
  let p := (ℤᵘᵖ).prev n
  have hp : p = n - 1 := (ℤᵘᵖ).prev_eq' (ComplexShape.up_mk _ _ (by omega))
  let : (K.cycles p).IsFlasque :=
    _root_.OAI.AlgebraicTopology.Sheaf.FlasqueLowerVanishing.TopCat.IsFlasque.BoundedBelowComplex.cycles_isFlasque_of_exact_le K N (n - 1)
      (fun j hj => (K.exactAt_iff_isZero_homology j).mpr (hK j (by omega)))
      hflasque p (by rw [hp])
  let : (F.obj (K.cycles ((ℤᵘᵖ).prev n))).IsFlasque :=
    inferInstanceAs ((K.cycles p).IsFlasque)
  let : (kernel (K.sc n).toCycles).IsFlasque :=
    _root_.OAI.AlgebraicTopology.Sheaf.FlasqueQuasiIso.TopCat.Presheaf.IsFlasque.of_iso (F.mapIso (kernelBoundaryToCyclesIso X K n))
  let : (K.sc n).X₁.IsFlasque := hflasque p
  let : (ShortComplex.LeftHomologyData.canonical (K.sc n)).IsPreservedBy F :=
    { g := inferInstance
      f' := _root_.OAI.AlgebraicTopology.Sheaf.FlasqueCokernel.TopCat.IsFlasque.forget_preservesCokernel (K.sc n).toCycles }
  exact Functor.PreservesLeftHomologyOf.mk' F (ShortComplex.LeftHomologyData.canonical (K.sc n))

/-- 最低次截面上同调预层是层。 -/
theorem sectionCohomologyPresheaf_isSheaf_lowest (N n : ℤ) [K.IsStrictlyGE N]
    (hK : ∀ j, j < n → IsZero (K.homology j)) (hflasque : ∀ j, (K.X j).IsFlasque) :
    CategoryTheory.Presheaf.IsSheaf (Opens.grothendieckTopology X)
      (_root_.OAI.AlgebraicTopology.Sheaf.CohomologyStalkVanishing.TopCat.sectionCohomologyPresheaf X K n) := by
  let := forget_preservesLeftHomologyOf_lowest X K N n hK hflasque
  let e : _root_.OAI.AlgebraicTopology.Sheaf.CohomologyStalkVanishing.TopCat.sectionCohomologyPresheaf X K n ≅ (K.homology n).obj :=
    (K.sc n).mapHomologyIso (forget AddCommGrpCat.{u} X)
  exact (CategoryTheory.Presheaf.isSheaf_of_iso_iff e).mpr (K.homology n).property

set_option backward.isDefEq.respectTransparency false in
/-- 从预层到上同调层的比较映射是同构，因为
该次数上的层化单位态射是同构。 -/
theorem sectionCohomologyPresheafToSheaf_isIso_lowest (N n : ℤ) [K.IsStrictlyGE N]
    (hK : ∀ j, j < n → IsZero (K.homology j)) (hflasque : ∀ j, (K.X j).IsFlasque) :
    IsIso (_root_.OAI.AlgebraicTopology.Sheaf.CohomologySection.TopCat.sectionCohomologyPresheafToSheaf X K n) := by
  let := isIso_toSheafify (Opens.grothendieckTopology X)
    (sectionCohomologyPresheaf_isSheaf_lowest X K N n hK hflasque)
  dsimp only [_root_.OAI.AlgebraicTopology.Sheaf.CohomologySection.TopCat.sectionCohomologyPresheafToSheaf]
  infer_instance

/-- 通过已定义的典范比较映射，每个开集上的最低次截面上同调
都可与该开集上相应上同调层的截面群等同。 -/
theorem sectionCohomologyToSheafSection_isIso_lowest (N n : ℤ) [K.IsStrictlyGE N]
    (hK : ∀ j, j < n → IsZero (K.homology j)) (hflasque : ∀ j, (K.X j).IsFlasque)
    (U : Opens X) : IsIso (_root_.OAI.AlgebraicTopology.Sheaf.CohomologySection.TopCat.sectionCohomologyToSheafSection X K n U) := by
  let := sectionCohomologyPresheafToSheaf_isIso_lowest X K N n hK hflasque
  dsimp only [_root_.OAI.AlgebraicTopology.Sheaf.CohomologySection.TopCat.sectionCohomologyToSheafSection]
  infer_instance

/-- 设 `X` 为拓扑空间，`K` 为 `X` 上以整数为指标的
阿贝尔群层的上链复形。假设 `K` 在低于 `N` 的各次为零，各项均为松层（所有限制映射
都是满射），且当 `j < n` 时有 `𝓗^j(K) = 0`。对每个开集 `U`，这个同构 `H^n(K(U)) ≅
Γ(U, 𝓗^n(K))` 将上闭链截面映到它在上同调层中的类。 -/
def lowestSectionCohomologyIso (N n : ℤ) [K.IsStrictlyGE N]
    (hK : ∀ j, j < n → IsZero (K.homology j)) (hflasque : ∀ j, (K.X j).IsFlasque)
    (U : Opens X) :
    (((_root_.OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation X U).mapHomologicalComplex ℤᵘᵖ).obj K).homology n ≅
      (K.homology n).presheaf.obj (op U) :=
  let := sectionCohomologyToSheafSection_isIso_lowest X K N n hK hflasque U
  asIso (_root_.OAI.AlgebraicTopology.Sheaf.CohomologySection.TopCat.sectionCohomologyToSheafSection X K n U)

end TopCat
end

end

end OAI.AlgebraicTopology.Sheaf.FlasqueLowestCohomology
