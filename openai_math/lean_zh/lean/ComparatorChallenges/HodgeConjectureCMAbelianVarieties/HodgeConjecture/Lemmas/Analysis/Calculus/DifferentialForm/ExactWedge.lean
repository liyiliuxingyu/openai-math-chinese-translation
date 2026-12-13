/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import HodgeConjecture.Mathlib.Analysis.NormedSpace.WedgeCovectors
import Mathlib.Analysis.Calculus.DifferentialForm.Basic

namespace OAI.Analysis.DifferentialForms.ExactWedge

/-!
# 恰当一形式的楔积

对 `p` 个标量函数在同一个集合内分别求微分，再取楔积，
就得到该集合上的一个微分 `p`-形式。本文件证明此形式是闭的。为此，将这些函数
合成一个映射，把所得形式与沿此映射对 `ℂ^p` 上的常值体积形式所作的拉回等同，
再应用外微分的自然性。

因此，用一个解析标量函数乘这样的楔积，所得形式的外微分就是
该标量函数的微分与原楔积的楔积。全纯 de Rham 复形仅需用到
Leibniz 法则的这一种情形。
-/

noncomputable section

open _root_.ContinuousAlternatingMap
open scoped ContDiff

namespace DifferentialForm

/-- 导数的楔积是标准常值体积形式的拉回。 -/
lemma wedgeFDerivWithin_eq_standardVolumeForm_comp
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (p : ℕ) (f : Fin p → E → ℂ) (s : Set E) (x : E)
    (hf : ∀ i, DifferentiableWithinAt ℂ (f i) s x)
    (hs : UniqueDiffWithinAt ℂ s x) :
    _root_.OAI.Analysis.Foundations.NormedSpaceWedgeCovectors.ContinuousAlternatingMap.wedgeCovectors ℂ E (fun i ↦ fderivWithin ℂ (f i) s x) =
      (_root_.OAI.Analysis.Foundations.NormedSpaceWedgeCovectors.ContinuousAlternatingMap.standardVolumeForm (Fin p)).compContinuousLinearMap
        (fderivWithin ℂ (fun y i ↦ f i y) s x) := by
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  rw [_root_.OAI.Analysis.Foundations.NormedSpaceWedgeCovectors.ContinuousAlternatingMap.wedgeCovectors_apply_eq_det,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,
    _root_.OAI.Analysis.Foundations.NormedSpaceWedgeCovectors.ContinuousAlternatingMap.standardVolumeForm, _root_.OAI.Analysis.Foundations.NormedSpaceWedgeCovectors.ContinuousAlternatingMap.wedgeCovectors_apply_eq_det]
  congr 1
  rw [fderivWithin_pi hf hs]
  simp

/-- 若干标量函数在同一集合内求微分后所得的楔积。 -/
def exactWedgeWithin (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (p : ℕ) (f : Fin p → E → ℂ) (s : Set E) :
    E → E [⋀^Fin p]→L[ℂ] ℂ :=
  fun x ↦ _root_.OAI.Analysis.Foundations.NormedSpaceWedgeCovectors.ContinuousAlternatingMap.wedgeCovectors ℂ E (fun i ↦ fderivWithin ℂ (f i) s x)

/-- 恰当一形式的楔积是闭的。证明时将其与常值体积形式的拉回
等同，再应用外微分的自然性。 -/
lemma extDerivWithin_exactWedgeWithin_eq_zero
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (p : ℕ) (f : Fin p → E → ℂ) (s : Set E) (x : E)
    (hs : IsOpen s) (hx : x ∈ s)
    (hf : ∀ i, ContDiffOn ℂ ω (f i) s) :
    extDerivWithin (exactWedgeWithin E p f s) s x = 0 := by
  let F : E → (Fin p → ℂ) := fun y i ↦ f i y
  let η : (Fin p → ℂ) → (Fin p → ℂ) [⋀^Fin p]→L[ℂ] ℂ :=
    fun _ ↦ _root_.OAI.Analysis.Foundations.NormedSpaceWedgeCovectors.ContinuousAlternatingMap.standardVolumeForm (Fin p)
  have hF : ContDiffWithinAt ℂ ω F s x := contDiffWithinAt_pi.2 fun i ↦ hf i x hx
  have hEq : Set.EqOn (exactWedgeWithin E p f s)
      (fun y ↦ (η (F y)).compContinuousLinearMap
        (fderivWithin ℂ F s y)) s := by
    intro y hy
    exact wedgeFDerivWithin_eq_standardVolumeForm_comp E p f s y
      (fun i ↦ (hf i y hy).differentiableWithinAt (by simp))
      (hs.uniqueDiffWithinAt hy)
  rw [extDerivWithin_congr' hEq hx]
  rw [extDerivWithin_pullback
    (hω := differentiableAt_const (x := F x) (_root_.OAI.Analysis.Foundations.NormedSpaceWedgeCovectors.ContinuousAlternatingMap.standardVolumeForm (Fin p)) |>.differentiableWithinAt)
    (hf := hF) (hr := by simp) (hs := hs.uniqueDiffOn)
    (hxc := by simpa [hs.interior_eq] using (show x ∈ closure s from subset_closure hx))
    (hxs := hx) (hst := Set.mapsTo_univ F s)]
  have hη : extDerivWithin η Set.univ (F x) = 0 := by
    rw [extDerivWithin, show fderivWithin ℂ η Set.univ (F x) = 0 from
      congrFun (fderivWithin_const (𝕜 := ℂ) (E := Fin p → ℂ)
        (s := Set.univ) (_root_.OAI.Analysis.Foundations.NormedSpaceWedgeCovectors.ContinuousAlternatingMap.standardVolumeForm (Fin p))) (F x)]
    exact map_zero _
  rw [hη]
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  simp [ContinuousAlternatingMap.compContinuousLinearMap_apply]

lemma exactWedgeWithin_differentiableWithinAt
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (p : ℕ) (f : Fin p → E → ℂ) (s : Set E) (x : E)
    (hs : IsOpen s) (hx : x ∈ s)
    (hf : ∀ i, ContDiffOn ℂ ω (f i) s) :
    DifferentiableWithinAt ℂ (exactWedgeWithin E p f s) s x := by
  let F : E → (Fin p → ℂ) := fun y i ↦ f i y
  let η : (Fin p → ℂ) → (Fin p → ℂ) [⋀^Fin p]→L[ℂ] ℂ :=
    fun _ ↦ _root_.OAI.Analysis.Foundations.NormedSpaceWedgeCovectors.ContinuousAlternatingMap.standardVolumeForm (Fin p)
  have hF : ContDiffWithinAt ℂ ω F s x := contDiffWithinAt_pi.2 fun i ↦ hf i x hx
  have hDF : DifferentiableWithinAt ℂ (fderivWithin ℂ F s) s x :=
    (hF.fderivWithin_right (m := 1) hs.uniqueDiffOn (by simp) hx).differentiableWithinAt
      one_ne_zero
  have hPull : DifferentiableWithinAt ℂ
      (fun y ↦ (η (F y)).compContinuousLinearMap (fderivWithin ℂ F s y)) s x :=
    DifferentiableWithinAt.continuousAlternatingMapCompContinuousLinearMap
      (differentiableWithinAt_const (c := _root_.OAI.Analysis.Foundations.NormedSpaceWedgeCovectors.ContinuousAlternatingMap.standardVolumeForm (Fin p))) hDF
  apply hPull.congr
  · intro y hy
    exact wedgeFDerivWithin_eq_standardVolumeForm_comp E p f s y
      (fun i ↦ (hf i y hy).differentiableWithinAt (by simp))
      (hs.uniqueDiffWithinAt hy)
  · exact wedgeFDerivWithin_eq_standardVolumeForm_comp E p f s x
      (fun i ↦ (hf i x hx).differentiableWithinAt (by simp))
      (hs.uniqueDiffWithinAt hx)

/-- 对 `a · df₁ ∧ ⋯ ∧ dfₚ` 作外微分得到
`da ∧ df₁ ∧ ⋯ ∧ dfₚ`。 -/
lemma extDerivWithin_smul_exactWedgeWithin
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (p : ℕ) (a : E → ℂ) (f : Fin p → E → ℂ) (s : Set E) (x : E)
    (hs : IsOpen s) (hx : x ∈ s) (ha : ContDiffOn ℂ ω a s)
    (hf : ∀ i, ContDiffOn ℂ ω (f i) s) :
    extDerivWithin (fun y ↦ a y • exactWedgeWithin E p f s y) s x =
      _root_.OAI.Analysis.Foundations.NormedSpaceWedgeCovectors.ContinuousAlternatingMap.wedgeCovectors ℂ E
        (Fin.cases (fderivWithin ℂ a s x)
          (fun i ↦ fderivWithin ℂ (f i) s x)) := by
  rw [extDerivWithin, fderivWithin_fun_smul
    (hs.uniqueDiffWithinAt hx)
    ((ha x hx).differentiableWithinAt (by simp))
    (exactWedgeWithin_differentiableWithinAt E p f s x hs hx hf),
    ContinuousAlternatingMap.alternatizeUncurryFin_add,
    ContinuousAlternatingMap.alternatizeUncurryFin_smul]
  change a x • extDerivWithin (exactWedgeWithin E p f s) s x + _ = _
  rw [extDerivWithin_exactWedgeWithin_eq_zero E p f s x hs hx hf, smul_zero, zero_add]
  rw [_root_.OAI.Analysis.Foundations.NormedSpaceWedgeCovectors.ContinuousAlternatingMap.wedgeCovectors_succ p]
  rfl

end DifferentialForm

end

end OAI.Analysis.DifferentialForms.ExactWedge
