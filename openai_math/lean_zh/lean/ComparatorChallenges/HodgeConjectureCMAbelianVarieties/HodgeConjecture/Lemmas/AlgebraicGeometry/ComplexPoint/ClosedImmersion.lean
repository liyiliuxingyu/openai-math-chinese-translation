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
import HodgeConjecture.Lemmas.AlgebraicGeometry.ClosedImmersion.ResidueField
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.AffineSpace

import HodgeConjecture.Mathlib.CategoryTheory.ConcreteCategory.Notation
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

namespace OAI.AlgebraicGeometry.ComplexPoint.ClosedImmersion

open _root_.AlgebraicGeometry

/-!
# 闭子概形的复点

本文件描述复概形的闭子概形的复点。利用截面的局部提升性质，
即模块
`HodgeConjecture.Lemmas.AlgebraicGeometry.ClosedImmersion.ResidueField` 中证明的结论，可将闭子概形的解析拓扑子基
与环境概形诱导的子基相等同。其解析像由支集落在闭子概形上的
所有复点组成，是一个闭集。因此，闭浸入
在复点空间上诱导拓扑闭嵌入。
-/

section

open _root_.CategoryTheory Opposite _root_.TopologicalSpace _root_.Topology

section

section

open _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point

variable {X Y : Over (Spec ↧ℂ)}

/-- 概形的单态射在复点集上诱导单射。 -/
lemma _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.map_injective_of_mono (i : X ⟶ Y) [Mono i] :
    Function.Injective (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map i) := fun _ _ h ↦ (cancel_mono i).mp h

section AnalyticClosedImmersion

variable {A B : Over (Spec ↧ℂ)} (i : A ⟶ B)

/-- 闭浸入的解析像恰由支集落在其概形论意义下的像上的
复点组成。 -/
lemma _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.range_map_of_closedImmersion [IsClosedImmersion i.left] :
    Set.range (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map i) =
      {y : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint B | y.underlying ∈ Set.range i.left} := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.underlying, (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.underlying_map i x).symm⟩
  · rintro ⟨x, hx⟩
    change i.left x = y.residueData.1 at hx
    let φ : A.left.residueField x ⟶ ↧ℂ :=
      (_root_.OAI.AlgebraicGeometry.ClosedImmersion.ResidueField.IsClosedImmersion.residueFieldIso x).inv ≫
        (B.left.residueFieldCongr hx).hom ≫ y.residueData.2
    let zHom : Spec ↧ℂ ⟶ A.left :=
      (Scheme.SpecToEquivOfField ℂ A.left).symm ⟨x, φ⟩
    have hzmap : zHom ≫ i.left = y.left := by
      dsimp only [zHom]
      rw [Scheme.SpecToEquivOfField_symm_apply, Category.assoc,
        ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
      rw [← Category.assoc, ← Spec.map_comp]
      dsimp [φ]
      rw [← _root_.OAI.AlgebraicGeometry.ClosedImmersion.ResidueField.IsClosedImmersion.residueFieldIso_hom,
        Iso.hom_inv_id_assoc, Spec.map_comp, Category.assoc,
        Scheme.residueFieldCongr_fromSpecResidueField]
      exact (Scheme.SpecToEquivOfField ℂ B.left).symm_apply_apply y.left
    have hz : zHom ≫ A.hom = 𝟙 _ := by
      rw [← Over.w i, ← Category.assoc, hzmap]
      exact Over.w y
    exact ⟨Over.homMk zHom hz, Over.OverMorphism.ext hzmap⟩

/-- 闭浸入的解析像是闭集。 -/
lemma _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.isClosed_range_map_of_closedImmersion [IsClosedImmersion i.left] :
    @IsClosed (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint B) _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.analyticTopology
      (Set.range (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map i)) := by
  rw [_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.range_map_of_closedImmersion i]
  apply isOpen_compl_iff.mp
  let U : B.left.Opens :=
    ⟨(Set.range i.left)ᶜ, i.left.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have h : IsOpen (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.overOpen U : Set (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint B)) :=
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.isOpen_overOpen (X := B) U
  convert h using 1
  ext y
  simp [_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.overOpen, U]

/-- 闭子概形的解析拓扑的每个子基开集在环境解析空间
诱导的拓扑下都是开集。 -/
lemma _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.isOpen_induced_chartSubbasic [IsClosedImmersion i.left]
    (U : B.left.Opens) (s : Γ(A.left, i.left ⁻¹ᵁ U)) (O : Set ℂ) (hO : IsOpen O) :
    @IsOpen (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint A)
      (TopologicalSpace.induced (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map i) _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.analyticTopology)
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.overOpen (i.left ⁻¹ᵁ U) ∩ _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.evaluate (i.left ⁻¹ᵁ U) s ⁻¹' O) := by
  let : TopologicalSpace (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint A) :=
    TopologicalSpace.induced (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map i) _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.analyticTopology
  rw [isOpen_iff_forall_mem_open]
  rintro z ⟨hzU, hzO⟩
  obtain ⟨V, hVU, ⟨r, hr⟩, hzV⟩ :=
    _root_.OAI.AlgebraicGeometry.ClosedImmersion.ResidueField.IsClosedImmersion.exists_local_ambient_lift U s z.underlying hzU
  let T : Set (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint B) :=
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.overOpen V ∩ _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.evaluate V r ⁻¹' O
  refine ⟨_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map i ⁻¹' T, ?_, ?_, ?_⟩
  · rintro w ⟨hwV, hwO⟩
    have hwV' : w.underlying ∈ i.left ⁻¹ᵁ V :=
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.mem_overOpen_map_iff i w V).mp hwV
    have hpre : i.left ⁻¹ᵁ V ≤ i.left ⁻¹ᵁ U :=
      leOfHom ((Opens.map i.left.base).map hVU)
    refine ⟨hpre hwV', ?_⟩
    have hmap := _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.evaluate_map i V r w
    change _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.evaluate (X := B) V r _ =
      _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.evaluate (X := A) (i.left ⁻¹ᵁ V) (i.left.app V r) w at hmap
    rw [hr] at hmap
    have hres := _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.evaluate_res (X := A)
      (U := i.left ⁻¹ᵁ U) (V := i.left ⁻¹ᵁ V) hpre s w hwV'
    have hsection :
        (((TopCat.Presheaf.pushforward CommRingCat i.left.base).obj A.left.presheaf).map hVU.op) s =
          A.left.presheaf.map (homOfLE hpre).op s := rfl
    rw [hsection] at hmap
    change _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.evaluate (i.left ⁻¹ᵁ U) s w ∈ O
    rw [hres]
    exact hmap ▸ hwO
  · exact (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.isOpen_overOpen_inter_preimage (X := B) V r O hO).preimage
      continuous_induced_dom
  · refine ⟨?_, ?_⟩
    · exact (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.mem_overOpen_map_iff i z V).mpr hzV
    · have hmap := _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.evaluate_map i V r z
      change _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.evaluate (X := B) V r _ =
        _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.evaluate (X := A) (i.left ⁻¹ᵁ V) (i.left.app V r) z at hmap
      rw [hr] at hmap
      have hpre : i.left ⁻¹ᵁ V ≤ i.left ⁻¹ᵁ U :=
        leOfHom ((Opens.map i.left.base).map hVU)
      have hres := _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.evaluate_res (X := A)
        (U := i.left ⁻¹ᵁ U) (V := i.left ⁻¹ᵁ V) hpre s z hzV
      have hsection :
          (((TopCat.Presheaf.pushforward CommRingCat i.left.base).obj A.left.presheaf).map hVU.op) s =
            A.left.presheaf.map (homOfLE hpre).op s := rfl
      rw [hsection] at hmap
      change _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.evaluate V r (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map i z) ∈ O
      rw [hmap]
      exact hres ▸ hzO

/-- 闭子概形上生成解析拓扑的每个集合，在环境解析空间
诱导的拓扑下都是开集。 -/
lemma _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.analyticSubbasis_isOpen_induced [IsClosedImmersion i.left]
    {W : Set (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint A)} (hW : W ∈ _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.analyticSubbasis) :
    @IsOpen (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint A)
      (TopologicalSpace.induced (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map i) _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.analyticTopology) W := by
  obtain ⟨U, s, O, hO, rfl⟩ := hW
  obtain ⟨q, hq, hpre⟩ :=
    i.left.isClosedEmbedding.isInducing.isOpen_iff.mp U.isOpen
  let Q : B.left.Opens := ⟨q, hq⟩
  have hQU : i.left ⁻¹ᵁ Q = U := Opens.ext hpre
  subst U
  exact _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.isOpen_induced_chartSubbasic i Q s O hO

/-- 闭浸入在复点空间上诱导子空间拓扑。 -/
lemma _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.isInducing_map_of_closedImmersion [IsClosedImmersion i.left] :
    @IsInducing (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint A) (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint B)
      _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.analyticTopology _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.analyticTopology (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map i) := by
  rw [isInducing_iff]
  apply le_antisymm
  · exact continuous_iff_le_induced.mp (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.continuous_map i)
  · rw [show (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.analyticTopology : TopologicalSpace (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint A)) =
      .generateFrom _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.analyticSubbasis from _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.analyticTopology_eq_generateFrom]
    exact le_generateFrom_iff_subset_isOpen.mpr fun _ hW ↦
      _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.analyticSubbasis_isOpen_induced i hW

/-- 闭浸入在复点空间上诱导拓扑嵌入。 -/
lemma _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.isEmbedding_map_of_closedImmersion [IsClosedImmersion i.left] :
    @IsEmbedding (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint A) (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint B)
      _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.analyticTopology _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.analyticTopology (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map i) := by
  let : Mono i := Over.mono_of_mono_left i
  exact ⟨_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.isInducing_map_of_closedImmersion i, _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.map_injective_of_mono i⟩

/-- 闭浸入在复点空间上诱导拓扑闭嵌入。 -/
lemma _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.isClosedEmbedding_map_of_closedImmersion [IsClosedImmersion i.left] :
    @IsClosedEmbedding (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint A) (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint B)
      _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.analyticTopology _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.analyticTopology (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map i) := by
  exact ⟨_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.isEmbedding_map_of_closedImmersion i, _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.isClosed_range_map_of_closedImmersion i⟩

end AnalyticClosedImmersion

end

end

end

end OAI.AlgebraicGeometry.ComplexPoint.ClosedImmersion
