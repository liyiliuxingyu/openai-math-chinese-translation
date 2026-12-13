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
import HodgeConjecture.Lemmas.AlgebraicTopology.LocalHomology.ComplexClassLinearInvariance
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.RelativePairExcision
import Mathlib.Analysis.Calculus.FDeriv.Basic

namespace OAI.AlgebraicTopology.LocalHomology.ComplexClassDifferentiableInvariance

/-!
# 复局部类在可微坐标变换下的不变性

本文件给出比较复坐标卡时所需的非线性局部映射度论证。若一个
连续映射固定原点，在原点处复可微且导数可逆，
则在充分小的邻域上，从该映射到其导数的直线同伦在原点以外
不会取到原点。利用点切除，可将这一局部同伦转化为对
环境空间局部同调群上两个诱导映射的比较。结合复线性情形的计算，
可知该映射保持标准复局部类。

唯一的整体条件是定义环境空间及其去点子空间所成空间对的自映射
所必需的条件，即映射在原点以外没有零点。在坐标卡的应用中，
这由坐标变换的单射性推出。
-/

noncomputable section

open _root_.CategoryTheory _root_.Topology Filter Asymptotics

section
namespace Singular

variable (d : ℕ)

/-- 以原点为唯一零点的连续映射定义了复仿射空间及其去心子空间
所成空间对的一个自映射。 -/
def complexPuncturedPairMapOf
    (f : (Fin d → ℂ) → (Fin d → ℂ)) (hf : Continuous f)
    (hf_ne : ∀ z, z ≠ 0 → f z ≠ 0) :
    _root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℂ d ⟶ _root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℂ d :=
  TopPair.ofHom
    (TopCat.ofHom ⟨f, hf⟩)
    (TopCat.ofHom
      ⟨fun z ↦ ⟨f z.1, hf_ne z.1 z.2⟩,
        by fun_prop⟩)
    (by ext z; rfl)

@[simp]
lemma complexPuncturedPairMapOf_fst_apply
    (f : (Fin d → ℂ) → (Fin d → ℂ)) (hf : Continuous f)
    (hf_ne : ∀ z, z ≠ 0 → f z ≠ 0) (z : Fin d → ℂ) :
    TopPair.Hom.fst (complexPuncturedPairMapOf d f hf hf_ne) z = f z := rfl

/-- 由点切除，指定点的任意开邻域上的同伦即可推出
环境空间的相对同调上的两个诱导映射相等。 -/
theorem relativeHomologyMap_eq_of_neighborhood_pairHomotopy
    {Y : TopPair} (n : ℕ) (F G : _root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℂ d ⟶ Y)
    (U : Set (Fin d → ℂ)) (hU : IsOpen U) (h0U : 0 ∈ U)
    (H : TopPair.Homotopy
      (_root_.OAI.AlgebraicTopology.Singular.RelativePairExcision.neighborhoodPointComplementPairMap U 0 ≫ F)
      (_root_.OAI.AlgebraicTopology.Singular.RelativePairExcision.neighborhoodPointComplementPairMap U 0 ≫ G)) :
    _root_.OAI.AlgebraicTopology.Singular.CohomologyTo.relativeHomologyMap ℚ n F = _root_.OAI.AlgebraicTopology.Singular.CohomologyTo.relativeHomologyMap ℚ n G := by
  ext a
  obtain ⟨b, rfl⟩ := _root_.OAI.AlgebraicTopology.Singular.RelativePairExcision.neighborhoodPointComplement_relativeHomologyMap_surjective
    U 0 hU h0U n a
  have h := (_root_.OAI.AlgebraicTopology.Singular.RelativeHomotopyInvariance.TopPair.Homotopy.relativeHomologyMap_apply_eq (R := ℚ) H) n b
  simpa only [_root_.OAI.AlgebraicTopology.Singular.CohomologyTo.relativeHomologyMap_comp, LinearMap.comp_apply] using h

/-- 从可微映射到其单射导数的直线同伦在充分小的
去心邻域内处处非零。

这是非线性局部映射度论证的分析核心。证明将
一阶近似误差与导数的反 Lipschitz 下界作比较。 -/
theorem exists_open_straightLine_ne_zero
    (f : (Fin d → ℂ) → (Fin d → ℂ)) (f' : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ))
    (hf0 : f 0 = 0) (hf' : HasFDerivAt f f' 0) (hf'_inj : Function.Injective f') :
    ∃ U : Set (Fin d → ℂ), IsOpen U ∧ 0 ∈ U ∧
      ∀ (t : unitInterval) (z : Fin d → ℂ), z ∈ U → z ≠ 0 →
        f' z + (((t : ℝ) : ℂ) • (f z - f' z)) ≠ 0 := by
  obtain ⟨K, hK_pos, hK⟩ :=
    f'.toLinearMap.injective_iff_antilipschitz.mp hf'_inj
  let ε : ℝ := ((K : ℝ) * 2)⁻¹
  have hK_real_pos : 0 < (K : ℝ) := by exact_mod_cast hK_pos
  have hε_pos : 0 < ε := by
    dsimp [ε]
    positivity
  have herr : ∀ᶠ z in nhds 0,
      ‖f z - f 0 - f' (z - 0)‖ ≤ ε * ‖z - 0‖ :=
    (isLittleO_iff.1 hf'.isLittleO) hε_pos
  rw [hf0] at herr
  simp only [sub_zero, sub_zero] at herr
  obtain ⟨U, hUsub, hUopen, h0U⟩ := mem_nhds_iff.mp herr
  refine ⟨U, hUopen, h0U, ?_⟩
  intro t z hzU hz
  have herr_z : ‖f z - f' z‖ ≤ ε * ‖z‖ := hUsub hzU
  have hbound : ‖z‖ ≤ (K : ℝ) * ‖f' z‖ := by
    have hbound' := hK.le_mul_dist z 0
    have h_apply (x : Fin d → ℂ) : f'.toLinearMap x = f' x := rfl
    simpa only [dist_eq_norm, h_apply, sub_zero, map_zero] using hbound'
  have hf'z_ne : f' z ≠ 0 := by
    simpa only [map_zero] using hf'_inj.ne hz
  have hf'z_pos : 0 < ‖f' z‖ := norm_pos_iff.mpr hf'z_ne
  have herr_lt : ‖f z - f' z‖ < ‖f' z‖ := by
    calc
      ‖f z - f' z‖ ≤ ε * ‖z‖ := herr_z
      _ ≤ ε * ((K : ℝ) * ‖f' z‖) :=
        mul_le_mul_of_nonneg_left hbound hε_pos.le
      _ = (1 / 2 : ℝ) * ‖f' z‖ := by
        rw [show ε * ((K : ℝ) * ‖f' z‖) =
            (ε * (K : ℝ)) * ‖f' z‖ by ring]
        congr 1
        dsimp [ε]
        field_simp [hK_real_pos.ne']
      _ < ‖f' z‖ := by nlinarith
  intro hzero
  have heq : f' z = -(((t : ℝ) : ℂ) • (f z - f' z)) :=
    eq_neg_iff_add_eq_zero.mpr hzero
  have ht : ‖((t : ℝ) : ℂ)‖ ≤ 1 := by
    simpa [Real.norm_eq_abs, abs_of_nonneg t.2.1] using t.2.2
  have hle : ‖f' z‖ ≤ ‖f z - f' z‖ := by
    calc
      ‖f' z‖ = ‖-(((t : ℝ) : ℂ) • (f z - f' z))‖ := congrArg norm heq
      _ = ‖((t : ℝ) : ℂ)‖ * ‖f z - f' z‖ := by rw [norm_neg, norm_smul]
      _ ≤ 1 * ‖f z - f' z‖ :=
        mul_le_mul_of_nonneg_right ht (norm_nonneg _)
      _ = ‖f z - f' z‖ := one_mul _
  exact (not_lt_of_ge hle) herr_lt

/-- 若映射在某邻域上连续，且在指定点以外均不取原点，
则得到从该邻域所成的空间对到标准去心空间对的映射。 -/
def complexNeighborhoodPuncturedPairMapOf
    (U : Set (Fin d → ℂ)) (f : (Fin d → ℂ) → (Fin d → ℂ))
    (hf : ContinuousOn f U)
    (hf_ne : ∀ z, z ∈ U → z ≠ 0 → f z ≠ 0) :
    _root_.OAI.AlgebraicTopology.Singular.RelativePairExcision.neighborhoodPointComplementPair U 0 ⟶ _root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℂ d :=
  TopPair.ofHom
    (TopCat.ofHom ⟨fun z ↦ f z.1, hf.domRestrict⟩)
    (TopCat.ofHom
      ⟨fun z ↦ ⟨f z.1.1, hf_ne z.1.1 z.1.2 z.2⟩,
        Continuous.subtype_mk (hf.domRestrict.comp continuous_subtype_val) _⟩)
    (by ext z; rfl)

/-- 在芽的层面构造局部直线同伦，只要求在其
定义邻域内满足连续性和非零条件。 -/
def complexStraightLineLocalPairHomotopy
    (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.det ≠ 0)
    (U : Set (Fin d → ℂ))
    (f : (Fin d → ℂ) → (Fin d → ℂ)) (hf : ContinuousOn f U)
    (hf_ne : ∀ z, z ∈ U → z ≠ 0 → f z ≠ 0)
    (hline : ∀ (t : unitInterval) (z : Fin d → ℂ), z ∈ U → z ≠ 0 →
      A.mulVec z + (((t : ℝ) : ℂ) • (f z - A.mulVec z)) ≠ 0) :
    TopPair.Homotopy
      (_root_.OAI.AlgebraicTopology.Singular.RelativePairExcision.neighborhoodPointComplementPairMap U 0 ≫ _root_.OAI.AlgebraicTopology.LocalHomology.ComplexClassLinearInvariance.Singular.complexMatrixPuncturedPairMap d A hA)
      (complexNeighborhoodPuncturedPairMapOf d U f hf hf_ne) where
  fst :=
    { toFun := fun tx ↦
        A.mulVec tx.2.1 + (((tx.1 : ℝ) : ℂ) • (f tx.2.1 - A.mulVec tx.2.1))
      continuous_toFun := by
        have hAz : Continuous (fun tx : unitInterval × U ↦ A.mulVec tx.2.1) :=
          A.mulVecLin.continuous_of_finiteDimensional.comp
            (continuous_subtype_val.comp continuous_snd)
        have hfz : Continuous (fun tx : unitInterval × U ↦ f tx.2.1) :=
          hf.domRestrict.comp continuous_snd
        have ht : Continuous (fun tx : unitInterval × U ↦ ((tx.1 : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
        exact hAz.add (ht.smul (hfz.sub hAz))
      map_zero_left := fun z ↦ by
        change A.mulVec z.1 + (((0 : unitInterval) : ℝ) : ℂ) •
          (f z.1 - A.mulVec z.1) = A.mulVec z.1
        simp
      map_one_left := fun z ↦ by
        change A.mulVec z.1 + (((1 : unitInterval) : ℝ) : ℂ) •
          (f z.1 - A.mulVec z.1) = f z.1
        simp }
  snd :=
    { toFun := fun tx ↦
        ⟨A.mulVec tx.2.1.1 +
            (((tx.1 : ℝ) : ℂ) • (f tx.2.1.1 - A.mulVec tx.2.1.1)),
          hline tx.1 tx.2.1.1 tx.2.1.2 tx.2.2⟩
      continuous_toFun := by
        apply Continuous.subtype_mk
        have hval : Continuous
            (fun tx : unitInterval × {u : U | u.1 ≠ 0} ↦ tx.2.1.1) :=
          continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
        have hAz : Continuous
            (fun tx : unitInterval × {u : U | u.1 ≠ 0} ↦ A.mulVec tx.2.1.1) :=
          A.mulVecLin.continuous_of_finiteDimensional.comp hval
        have hfz : Continuous
            (fun tx : unitInterval × {u : U | u.1 ≠ 0} ↦ f tx.2.1.1) :=
          hf.domRestrict.comp (continuous_subtype_val.comp continuous_snd)
        have ht : Continuous
            (fun tx : unitInterval × {u : U | u.1 ≠ 0} ↦ ((tx.1 : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
        exact hAz.add (ht.smul (hfz.sub hAz))
      map_zero_left := fun z ↦ by
        apply Subtype.ext
        change A.mulVec z.1.1 + (((0 : unitInterval) : ℝ) : ℂ) •
          (f z.1.1 - A.mulVec z.1.1) = A.mulVec z.1.1
        simp
      map_one_left := fun z ↦ by
        apply Subtype.ext
        change A.mulVec z.1.1 + (((1 : unitInterval) : ℝ) : ℂ) •
          (f z.1.1 - A.mulVec z.1.1) = f z.1.1
        simp }
  w := rfl

/-- 局部坐标变换定理。在给定坐标域 `U` 所含的某个开邻域 `V` 上，
局部映射将标准局部类经由点切除得到的每一个提升
都映回标准局部类。 -/
theorem exists_open_complexDifferentiable_localClass_invariance
    (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.det ≠ 0)
    (U : Set (Fin d → ℂ)) (hU : IsOpen U) (h0U : 0 ∈ U)
    (f : (Fin d → ℂ) → (Fin d → ℂ)) (hf : ContinuousOn f U)
    (hf0 : f 0 = 0)
    (hf' : HasFDerivAt f
      (A.mulVecLin.toContinuousLinearMap : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) 0) :
    ∃ (V : Set (Fin d → ℂ)) (hVU : V ⊆ U)
        (hf_ne : ∀ z, z ∈ V → z ≠ 0 → f z ≠ 0),
      IsOpen V ∧ 0 ∈ V ∧
      ∀ c : _root_.OAI.AlgebraicTopology.Singular.Cohomology.RelativeHomology ℚ (_root_.OAI.AlgebraicTopology.Singular.RelativePairExcision.neighborhoodPointComplementPair V 0) (2 * d),
        _root_.OAI.AlgebraicTopology.Singular.CohomologyTo.relativeHomologyMap ℚ (2 * d) (_root_.OAI.AlgebraicTopology.Singular.RelativePairExcision.neighborhoodPointComplementPairMap V 0) c =
            _root_.OAI.AlgebraicTopology.LocalHomology.ComplexClass.Singular.standardComplexLocalClass ℚ d →
          _root_.OAI.AlgebraicTopology.Singular.CohomologyTo.relativeHomologyMap ℚ (2 * d)
              (complexNeighborhoodPuncturedPairMapOf d V f (hf.mono hVU) hf_ne) c =
            _root_.OAI.AlgebraicTopology.LocalHomology.ComplexClass.Singular.standardComplexLocalClass ℚ d := by
  let f' : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) :=
    A.mulVecLin.toContinuousLinearMap
  have hf'_apply (z : Fin d → ℂ) : f' z = A.mulVec z := rfl
  have hf'_inj : Function.Injective f' := fun x y hxy ↦
    A.mulVec_injective_of_det_ne_zero hA (by simpa only [← hf'_apply] using hxy)
  obtain ⟨W, hW, h0W, hline⟩ :=
    exists_open_straightLine_ne_zero d f f' hf0 hf' hf'_inj
  let V := U ∩ W
  have hV : IsOpen V := hU.inter hW
  have h0V : 0 ∈ V := ⟨h0U, h0W⟩
  have hlineV : ∀ (t : unitInterval) (z : Fin d → ℂ), z ∈ V → z ≠ 0 →
      A.mulVec z + (((t : ℝ) : ℂ) • (f z - A.mulVec z)) ≠ 0 := by
    intro t z hz hz0
    simpa only [hf'_apply] using hline t z hz.2 hz0
  have hfV : ContinuousOn f V := hf.mono Set.inter_subset_left
  have hf_neV : ∀ z, z ∈ V → z ≠ 0 → f z ≠ 0 := by
    intro z hz hz0
    simpa using hlineV (1 : unitInterval) z hz hz0
  refine ⟨V, Set.inter_subset_left, hf_neV, hV, h0V, ?_⟩
  intro c hc
  let H := complexStraightLineLocalPairHomotopy d A hA V f hfV hf_neV hlineV
  have hhom := (_root_.OAI.AlgebraicTopology.Singular.RelativeHomotopyInvariance.TopPair.Homotopy.relativeHomologyMap_apply_eq (R := ℚ) H) (2 * d) c
  calc
    _root_.OAI.AlgebraicTopology.Singular.CohomologyTo.relativeHomologyMap ℚ (2 * d)
        (complexNeighborhoodPuncturedPairMapOf d V f hfV hf_neV) c =
        _root_.OAI.AlgebraicTopology.Singular.CohomologyTo.relativeHomologyMap ℚ (2 * d)
          (_root_.OAI.AlgebraicTopology.Singular.RelativePairExcision.neighborhoodPointComplementPairMap V 0 ≫
            _root_.OAI.AlgebraicTopology.LocalHomology.ComplexClassLinearInvariance.Singular.complexMatrixPuncturedPairMap d A hA) c := hhom.symm
    _ = _root_.OAI.AlgebraicTopology.Singular.CohomologyTo.relativeHomologyMap ℚ (2 * d) (_root_.OAI.AlgebraicTopology.LocalHomology.ComplexClassLinearInvariance.Singular.complexMatrixPuncturedPairMap d A hA)
        (_root_.OAI.AlgebraicTopology.Singular.CohomologyTo.relativeHomologyMap ℚ (2 * d) (_root_.OAI.AlgebraicTopology.Singular.RelativePairExcision.neighborhoodPointComplementPairMap V 0) c) := by
          rw [_root_.OAI.AlgebraicTopology.Singular.CohomologyTo.relativeHomologyMap_comp]
          rfl
    _ = _root_.OAI.AlgebraicTopology.Singular.CohomologyTo.relativeHomologyMap ℚ (2 * d) (_root_.OAI.AlgebraicTopology.LocalHomology.ComplexClassLinearInvariance.Singular.complexMatrixPuncturedPairMap d A hA)
        (_root_.OAI.AlgebraicTopology.LocalHomology.ComplexClass.Singular.standardComplexLocalClass ℚ d) := by rw [hc]
    _ = _root_.OAI.AlgebraicTopology.LocalHomology.ComplexClass.Singular.standardComplexLocalClass ℚ d :=
      _root_.OAI.AlgebraicTopology.LocalHomology.ComplexClassLinearInvariance.Singular.relativeHomologyMap_complexMatrix_standardComplexLocalClass d A hA

/-- 给定从可逆复线性映射到非线性映射且保持去心条件的直线同伦，
将定义域限制到这条直线避开原点的邻域后，
就得到空间对映射之间的同伦。 -/
def complexStraightLineNeighborhoodPairHomotopy
    (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.det ≠ 0)
    (f : (Fin d → ℂ) → (Fin d → ℂ)) (hf : Continuous f)
    (hf_ne : ∀ z, z ≠ 0 → f z ≠ 0)
    (U : Set (Fin d → ℂ))
    (hline : ∀ (t : unitInterval) (z : Fin d → ℂ), z ∈ U → z ≠ 0 →
      A.mulVec z + (((t : ℝ) : ℂ) • (f z - A.mulVec z)) ≠ 0) :
    TopPair.Homotopy
      (_root_.OAI.AlgebraicTopology.Singular.RelativePairExcision.neighborhoodPointComplementPairMap U 0 ≫
        _root_.OAI.AlgebraicTopology.LocalHomology.ComplexClassLinearInvariance.Singular.complexMatrixPuncturedPairMap d A hA)
      (_root_.OAI.AlgebraicTopology.Singular.RelativePairExcision.neighborhoodPointComplementPairMap U 0 ≫
        complexPuncturedPairMapOf d f hf hf_ne) where
  fst :=
    { toFun := fun tx ↦
        A.mulVec tx.2.1 + (((tx.1 : ℝ) : ℂ) • (f tx.2.1 - A.mulVec tx.2.1))
      continuous_toFun := by fun_prop
      map_zero_left := fun z ↦ by
        change A.mulVec z.1 + (((0 : unitInterval) : ℝ) : ℂ) •
          (f z.1 - A.mulVec z.1) = A.mulVec z.1
        simp
      map_one_left := fun z ↦ by
        change A.mulVec z.1 + (((1 : unitInterval) : ℝ) : ℂ) •
          (f z.1 - A.mulVec z.1) = f z.1
        simp }
  snd :=
    { toFun := fun tx ↦
        ⟨A.mulVec tx.2.1.1 +
            (((tx.1 : ℝ) : ℂ) • (f tx.2.1.1 - A.mulVec tx.2.1.1)),
          hline tx.1 tx.2.1.1 tx.2.1.2 tx.2.2⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun z ↦ by
        apply Subtype.ext
        change A.mulVec z.1.1 + (((0 : unitInterval) : ℝ) : ℂ) •
          (f z.1.1 - A.mulVec z.1.1) = A.mulVec z.1.1
        simp
      map_one_left := fun z ↦ by
        apply Subtype.ext
        change A.mulVec z.1.1 + (((1 : unitInterval) : ℝ) : ℂ) •
          (f z.1.1 - A.mulVec z.1.1) = f z.1.1
        simp }
  w := rfl

/-- 若连续映射固定原点、无其他零点，且在原点处的复导数可逆，
则它保持标准复局部同调类。

只要求直线同伦的芽满足避零条件。
`exists_open_straightLine_ne_zero` 构造出满足此条件的开邻域，再由点切除
在相对同调上消去该邻域的包含映射。 -/
theorem relativeHomologyMap_complexDifferentiable_standardComplexLocalClass
    (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.det ≠ 0)
    (f : (Fin d → ℂ) → (Fin d → ℂ)) (hf : Continuous f)
    (hf0 : f 0 = 0) (hf_ne : ∀ z, z ≠ 0 → f z ≠ 0)
    (hf' : HasFDerivAt f
      (A.mulVecLin.toContinuousLinearMap : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) 0) :
    _root_.OAI.AlgebraicTopology.Singular.CohomologyTo.relativeHomologyMap ℚ (2 * d) (complexPuncturedPairMapOf d f hf hf_ne)
        (_root_.OAI.AlgebraicTopology.LocalHomology.ComplexClass.Singular.standardComplexLocalClass ℚ d) =
      _root_.OAI.AlgebraicTopology.LocalHomology.ComplexClass.Singular.standardComplexLocalClass ℚ d := by
  let f' : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) :=
    A.mulVecLin.toContinuousLinearMap
  have hf'_apply (z : Fin d → ℂ) : f' z = A.mulVec z := rfl
  have hf'_inj : Function.Injective f' := fun x y hxy ↦
    A.mulVec_injective_of_det_ne_zero hA (by simpa only [← hf'_apply] using hxy)
  obtain ⟨U, hU, h0U, hline⟩ :=
    exists_open_straightLine_ne_zero d f f' hf0 hf' hf'_inj
  have hline' : ∀ (t : unitInterval) (z : Fin d → ℂ), z ∈ U → z ≠ 0 →
      A.mulVec z + (((t : ℝ) : ℂ) • (f z - A.mulVec z)) ≠ 0 := by
    simpa only [hf'_apply] using hline
  let H := complexStraightLineNeighborhoodPairHomotopy d A hA f hf hf_ne U hline'
  have hmaps := relativeHomologyMap_eq_of_neighborhood_pairHomotopy d (2 * d)
    (_root_.OAI.AlgebraicTopology.LocalHomology.ComplexClassLinearInvariance.Singular.complexMatrixPuncturedPairMap d A hA)
    (complexPuncturedPairMapOf d f hf hf_ne) U hU h0U H
  rw [← hmaps]
  exact _root_.OAI.AlgebraicTopology.LocalHomology.ComplexClassLinearInvariance.Singular.relativeHomologyMap_complexMatrix_standardComplexLocalClass d A hA

end Singular
end

end

end OAI.AlgebraicTopology.LocalHomology.ComplexClassDifferentiableInvariance
