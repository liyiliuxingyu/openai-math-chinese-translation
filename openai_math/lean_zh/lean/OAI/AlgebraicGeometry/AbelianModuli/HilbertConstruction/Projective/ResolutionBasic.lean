/-
Copyright (c) 2021 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison, Joël Riou
This file has been modified.
-/
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 投射分解基础 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.ResolutionBasic

noncomputable section

/- 已改写为 HilbertConstruction 内部使用的声明，只保留带结构的投射分解及其
增广映射的余核性质和在正次数上的正合性。 -/

universe v u v' u'

open _root_.CategoryTheory

open Category Limits _root_.ChainComplex _root_.HomologicalComplex

variable {C : Type u} [Category.{v} C]

open Projective

variable [HasZeroObject C] [HasZeroMorphisms C]

/--
一个 `ProjectiveResolution Z` 由投射对象组成的、以 `ℕ` 为指标的带结构链复形，
以及从该复形到只在次数 `0` 处为 `Z` 的复形的拟同构构成。
-/
structure ProjectiveResolution (Z : C) where
  /-- 投射分解中所用的链复形 -/
  complex : ChainComplex C ℕ
  /-- 链复形在每个次数上都必须是投射对象 -/
  projective : ∀ n, Projective (complex.X n) := by infer_instance
  /-- 链复形必须有同调 -/
  [hasHomology : ∀ i, complex.HasHomology i]
  /-- 到只在次数 `0` 处为 `Z` 的单项链复形的态射 -/
  π : complex ⟶ (ChainComplex.single₀ C).obj Z
  /-- 到只在次数 `0` 处为 `Z` 的单项链复形的态射是拟同构 -/
  quasiIso : QuasiIso π := by infer_instance

open ProjectiveResolution in
attribute [instance] projective hasHomology ProjectiveResolution.quasiIso

namespace ProjectiveResolution

variable {Z : C} (P : ProjectiveResolution Z)

lemma complex_exactAt_succ (n : ℕ) :
    P.complex.ExactAt (n + 1) := by
  rw [← quasiIsoAt_iff_exactAt' P.π (n + 1) (exactAt_succ_single_obj _ _)]
  infer_instance

lemma exact_succ (n : ℕ) :
    (ShortComplex.mk _ _ (P.complex.d_comp_d (n + 2) (n + 1) n)).Exact :=
  ((HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n) (by simp only [prev]; rfl)
    (by simp)).1 (P.complex_exactAt_succ n)

@[simp]
theorem π_f_succ (n : ℕ) : P.π.f (n + 1) = 0 :=
  (isZero_single_obj_X _ _ _ _ (by simp)).eq_of_tgt _ _

@[reassoc (attr := simp)]
theorem complex_d_comp_π_f_zero :
    P.complex.d 1 0 ≫ P.π.f 0 = 0 := by
  rw [← P.π.comm 1 0, single_obj_d, comp_zero]

theorem complex_d_succ_comp (n : ℕ) :
    P.complex.d n (n + 1) ≫ P.complex.d (n + 1) (n + 2) = 0 := by
  simp

/-- 当 `P: ProjectiveResolution Z` 时，由复合
`P.complex.X 1 ⟶ P.complex.X 0 ⟶ Z` 给出的（极限）余核余叉。 -/
@[simp]
noncomputable def cokernelCofork : CokernelCofork (P.complex.d 1 0) :=
  CokernelCofork.ofπ _ P.complex_d_comp_π_f_zero

/-- 当 `P: ProjectiveResolution Z` 时，`Z` 是 `P.complex.X 1 ⟶ P.complex.X 0` 的余核。 -/
noncomputable def isColimitCokernelCofork : IsColimit (P.cokernelCofork) := by
  refine IsColimit.ofIsoColimit (P.complex.opcyclesIsCokernel 1 0 (by simp)) ?_
  refine Cofork.ext (P.complex.isoHomologyι₀.symm ≪≫ isoOfQuasiIsoAt P.π 0 ≪≫
    singleObjHomologySelfIso _ _ _) ?_
  change P.complex.pOpcycles 0 ≫ P.complex.isoHomologyι₀.inv ≫
    homologyMap P.π 0 ≫ (singleObjHomologySelfIso (ComplexShape.down ℕ) 0 Z).hom = P.π.f 0
  apply (cancel_mono (singleObjOpcyclesSelfIso (ComplexShape.down ℕ) 0 Z).hom).mp
  rw [assoc, assoc, assoc, singleObjHomologySelfIso_hom_singleObjOpcyclesSelfIso_hom]
  change P.complex.pOpcycles 0 ≫ P.complex.isoHomologyι₀.inv ≫
      homologyMap P.π 0 ≫ (((ChainComplex.single₀ C).obj Z).isoHomologyι₀).hom = _
  rw [isoHomologyι₀_inv_naturality_assoc, Iso.inv_hom_id, comp_id, p_opcyclesMap]
  have hs : (singleObjOpcyclesSelfIso (ComplexShape.down ℕ) 0 Z).hom =
      ((ChainComplex.single₀ C).obj Z).pOpcycles 0 := by
    change (𝟙 Z) ≫ ((ChainComplex.single₀ C).obj Z).pOpcycles 0 = _
    exact id_comp _
  rw [hs]
  rfl

instance (n : ℕ) : Epi (P.π.f n) := by
  cases n with
  | zero => exact epi_of_isColimit_cofork P.isColimitCokernelCofork
  | succ n => exact (isZero_single_obj_X _ _ _ _ (by simp)).epi (P.π.f (n + 1))

end ProjectiveResolution

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.ResolutionBasic
