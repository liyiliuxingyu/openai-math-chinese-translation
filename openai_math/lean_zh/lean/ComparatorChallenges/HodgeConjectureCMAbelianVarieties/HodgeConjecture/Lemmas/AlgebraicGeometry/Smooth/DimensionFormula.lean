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
import HodgeConjecture.Mathlib.RingTheory.SmoothKrullDimension
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.Dimension
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.SmoothCoordinates
import HodgeConjecture.Mathlib.CategoryTheory.ConcreteCategory.Notation
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Unramified.LocalStructure

namespace OAI.AlgebraicGeometry.Smooth.DimensionFormula

open _root_.AlgebraicGeometry

/-!
# 光滑复概形的维数界

本文件证明由光滑复坐标推出的、不依赖链状性维数公式的
维数论结论。所用的交换代数结果来自
`HodgeConjecture.Mathlib.RingTheory.SmoothKrullDimension`，该结果表明相对维数
为 `d` 的标准光滑复代数的 Krull 维数不超过 `d`。

因此，对光滑复概形，由仿射坐标邻域可以得到整体估计
`height x + coheight x ≤ d`。反向不等式及由此得到的等式就是链状性
维数公式。利用 Mathlib 现有接口尚不能推出该公式，
这里也未将其作为假设。
-/

noncomputable section

open _root_.CategoryTheory _root_.Topology

section

variable {X : Scheme}

/-- 仿射开集的序理论 Krull 维数等于其截面环的
环论 Krull 维数。 -/
lemma orderKrullDim_affineOpen_eq_ringKrullDim (U : X.Opens) (hU : IsAffineOpen U) :
    Order.krullDim U = ringKrullDim Γ(X, U) := by
  calc
    Order.krullDim U = topologicalKrullDim U :=
      (_root_.OAI.AlgebraicGeometry.Cycle.ComponentDimension.Scheme.topologicalKrullDim_eq_orderKrullDim U.toScheme).symm
    _ = topologicalKrullDim (PrimeSpectrum Γ(X, U)) :=
      hU.isoSpec.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq
    _ = ringKrullDim Γ(X, U) :=
      PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _

/-- 若每一点都有 Krull 维数至多为 `d` 的开邻域，则整个概形的
Krull 维数也至多为 `d`。

证明时将每条有限特殊化链放在其最小元的一个邻域中。链中
其他各点都是该点的泛化点，因而也在这个开集内。 -/
lemma Scheme.orderKrullDim_le_of_exists_open_orderKrullDim_le (X : Scheme) (d : ℕ)
    (h : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Order.krullDim U ≤ d) :
    Order.krullDim X ≤ d := by
  cases isEmpty_or_nonempty X with
  | inl hX =>
      rw [Order.krullDim_eq_bot]
      exact bot_le
  | inr hX =>
      let : Nonempty X := hX
      rw [Order.krullDim_eq_iSup_length]
      refine WithBot.coe_le_coe.mpr (iSup_le fun l ↦ ?_)
      obtain ⟨U, hhead, hU⟩ := h l.head
      have hmem (i : Fin (l.length + 1)) : l i ∈ U := by
        have hle : l.head ≤ l i := l.monotone (Fin.zero_le i)
        rw [Scheme.le_iff_specializes] at hle
        exact hle.mem_open U.isOpen hhead
      have hlt (a b : U.toScheme) (hab : U.ι.base a < U.ι.base b) : a < b := by
        rw [lt_iff_le_not_ge]
        constructor
        · rw [Scheme.le_iff_specializes]
          apply U.isOpenEmbedding.isInducing.specializes_iff.mp
          rw [← Scheme.le_iff_specializes]
          exact hab.le
        · intro hback
          apply (not_le_of_gt hab)
          rw [Scheme.le_iff_specializes] at hback ⊢
          exact U.isOpenEmbedding.isInducing.specializes_iff.mpr hback
      let lU : LTSeries U :=
        { length := l.length
          toFun := fun i ↦ ⟨l i, hmem i⟩
          step := fun i ↦ by
            simpa only [Set.mem_ofPred_eq] using
              hlt (⟨l i.castSucc, hmem i.castSucc⟩ : U.toScheme)
                (⟨l i.succ, hmem i.succ⟩ : U.toScheme) (l.step i) }
      have hlength : (l.length : WithBot ℕ∞) ≤ Order.krullDim U :=
        Order.le_krullDim_iff.mpr ⟨lU, rfl⟩
      exact WithBot.coe_le_coe.mp (hlength.trans hU)

variable {f : X ⟶ Spec ↧ℂ} {d : ℕ}

/-- 相对维数为 `d` 的光滑复概形的序理论 Krull 维数
至多为 `d`。 -/
lemma SmoothOfRelativeDimension.orderKrullDim_le_complex
    [SmoothOfRelativeDimension d f] : Order.krullDim X ≤ d := by
  apply _root_.OAI.AlgebraicGeometry.Smooth.DimensionFormula.Scheme.orderKrullDim_le_of_exists_open_orderKrullDim_le X d
  intro x
  obtain ⟨U, hU, hxU, hsmooth⟩ :=
    _root_.OAI.AlgebraicGeometry.ComplexPoint.SmoothCoordinates.SmoothOfRelativeDimension.exists_affine_isStandardSmoothOfRelativeDimension
      (d := d) f x
  refine ⟨U, hxU, ?_⟩
  rw [orderKrullDim_affineOpen_eq_ringKrullDim U hU]
  exact (_root_.OAI.Algebra.RingTheory.SmoothKrullDimension.RingHom.IsStandardSmoothOfRelativeDimension.ringKrullDim_le_complex (_root_.OAI.AlgebraicGeometry.ComplexPoint.SmoothCoordinates.algebraMap_isStandardSmoothOfRelativeDimension
    (d := d) (Over.mk f) hsmooth))

/-- 在相对维数为 `d` 的光滑复概形的每一点处，序理论意义下的
维数与余维之和都不超过 `d`。 -/
lemma SmoothOfRelativeDimension.height_add_coheight_le_complex
    [SmoothOfRelativeDimension d f] (x : X) :
    Order.height x + Order.coheight x ≤ d := by
  let : Nonempty X := ⟨x⟩
  have hpoint :
      (↑(Order.height x + Order.coheight x) : WithBot ℕ∞) ≤ Order.krullDim X := by
    rw [Order.krullDim_eq_iSup_height_add_coheight_of_nonempty]
    exact WithBot.coe_le_coe.mpr (le_iSup (fun y : X ↦
      Order.height y + Order.coheight y) x)
  exact WithBot.coe_le_coe.mp
    (hpoint.trans (_root_.OAI.AlgebraicGeometry.Smooth.DimensionFormula.SmoothOfRelativeDimension.orderKrullDim_le_complex
      (f := f) (d := d)))

/-- 若光滑 `d` 维复代数簇中的点的余高度为 `p`，则其高度至多为 `d - p`。
这是无须链状性即可得到的维数公式的一个方向。 -/
lemma SmoothOfRelativeDimension.height_le_sub_of_coheight_eq
    [SmoothOfRelativeDimension d f] (x : X) {p : ℕ} (hx : Order.coheight x = p) :
    Order.height x ≤ d - p := by
  apply ENat.le_sub_of_add_le_right (by simp)
  rw [← hx]
  exact _root_.OAI.AlgebraicGeometry.Smooth.DimensionFormula.SmoothOfRelativeDimension.height_add_coheight_le_complex
    (f := f) (d := d) x

/-- 相对维数为 `d` 的光滑复概形的每一点的余高度都不超过 `d`。 -/
lemma SmoothOfRelativeDimension.coheight_le_complex
    [SmoothOfRelativeDimension d f] (x : X) : Order.coheight x ≤ d := by
  calc
    Order.coheight x ≤ Order.height x + Order.coheight x := le_add_left le_rfl
    _ ≤ d := _root_.OAI.AlgebraicGeometry.Smooth.DimensionFormula.SmoothOfRelativeDimension.height_add_coheight_le_complex
      (f := f) (d := d) x

end

end

end OAI.AlgebraicGeometry.Smooth.DimensionFormula
