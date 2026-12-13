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
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Calculus.FDeriv.Pi

namespace OAI.Analysis.Foundations.NormedSpaceWedgeCovectors

open _root_.ContinuousAlternatingMap

/-!
# 连续余向量的楔积

赋范空间上连续线性泛函的楔积是一个交替形式，它在一族向量上的值
为相应配对矩阵的行列式。本文件通过将余向量的乘积
交替化来构造楔积，证明行列式公式，并推导出它关于各余向量变元的多重线性
与交替性。

在 `ι' → 𝕜` 上，坐标投影的楔积是标准体积形式，且每个连续
交替形式都是坐标投影楔积的有限线性组合。展开系数
是作用于该形式的连续线性泛函，因此若形式解析地依赖于某一参数，
各系数也解析地依赖于该参数。
-/

noncomputable section

namespace ContinuousAlternatingMap
open _root_.ContinuousAlternatingMap

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (𝕜 E) in
/-- 用交替化构造连续线性泛函的楔积。 -/
def wedgeCovectors (L : ι → E →L[𝕜] 𝕜) : E [⋀^ι]→L[𝕜] 𝕜 :=
  ContinuousMultilinearMap.alternatization
    ((ContinuousMultilinearMap.mkPiAlgebra 𝕜 ι 𝕜).compContinuousLinearMap L)

/-- 余向量楔积的取值等于配对矩阵的行列式。 -/
lemma wedgeCovectors_apply_eq_det (L : ι → E →L[𝕜] 𝕜) (v : ι → E) :
      wedgeCovectors 𝕜 E L v = Matrix.det
        (Matrix.of (fun i j ↦ L i (v j))) := by
  rw [wedgeCovectors, ContinuousMultilinearMap.alternatization_apply_apply,
    ← Matrix.det_transpose, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp

/-- 当指标类型为空时，余向量的楔积是常值形式 `1`。 -/
@[simp]
lemma wedgeCovectors_of_isEmpty [IsEmpty ι] (L : ι → E →L[𝕜] 𝕜) :
    wedgeCovectors 𝕜 E L = ContinuousAlternatingMap.constOfIsEmpty 𝕜 E ι 1 :=
  ContinuousAlternatingMap.ext fun _ ↦ by simp [wedgeCovectors_apply_eq_det]

/-- 在零次情形，余向量的楔积是常值形式 `1`。 -/
lemma wedgeCovectors_zero (L : Fin 0 → E →L[𝕜] 𝕜) :
    wedgeCovectors 𝕜 E L = ContinuousAlternatingMap.constOfIsEmpty 𝕜 E (Fin 0) 1 :=
  wedgeCovectors_of_isEmpty L

/-- 沿第一个余向量展开楔积，得到经交替化的反柯里化映射。 -/
lemma wedgeCovectors_succ (p : ℕ) (L : Fin (p + 1) → E →L[𝕜] 𝕜) :
    wedgeCovectors 𝕜 E L =
      ContinuousAlternatingMap.alternatizeUncurryFin
        (ContinuousLinearMap.smulRight (L 0) (wedgeCovectors 𝕜 E (fun i ↦ L i.succ))) := by
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  rw [wedgeCovectors_apply_eq_det, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    Matrix.det_succ_row_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [ContinuousLinearMap.smulRight_apply, Matrix.of_apply,
    zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  rw [wedgeCovectors_apply_eq_det, mul_assoc]
  congr 2

/-- 楔积关于每个余向量具有可加性。 -/
lemma wedgeCovectors_update_add
    (L : ι → E →L[𝕜] 𝕜) (i : ι) (a b : E →L[𝕜] 𝕜) :
    wedgeCovectors 𝕜 E (Function.update L i (a + b)) =
      wedgeCovectors 𝕜 E (Function.update L i a) +
        wedgeCovectors 𝕜 E (Function.update L i b) := by
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  simp only [ContinuousAlternatingMap.add_apply, wedgeCovectors_apply_eq_det]
  have h (x : E →L[𝕜] 𝕜) : Matrix.of (fun k j ↦ (Function.update L i x) k (v j)) =
      (Matrix.of (fun k j ↦ L k (v j))).updateRow i (fun j ↦ x (v j)) := by
    ext k j; obtain rfl | h := eq_or_ne k i <;> simp [*]
  rw [h (a + b), h a, h b]
  exact Matrix.det_updateRow_add _ i _ _

/-- 楔积关于每个余向量具有齐次性。 -/
lemma wedgeCovectors_update_smul
    (L : ι → E →L[𝕜] 𝕜) (i : ι) (c : 𝕜) (a : E →L[𝕜] 𝕜) :
    wedgeCovectors 𝕜 E (Function.update L i (c • a)) =
      c • wedgeCovectors 𝕜 E (Function.update L i a) := by
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  simp only [ContinuousAlternatingMap.smul_apply, wedgeCovectors_apply_eq_det]
  have h (x : E →L[𝕜] 𝕜) : Matrix.of (fun k j ↦ (Function.update L i x) k (v j)) =
      (Matrix.of (fun k j ↦ L k (v j))).updateRow i (fun j ↦ x (v j)) := by
    ext k j; obtain rfl | h := eq_or_ne k i <;> simp [*]
  rw [h (c • a), h a]
  simp only [_root_.smul_apply]
  exact Matrix.det_updateRow_smul _ i c _

/-- 若两个余向量相同，则其所在的楔积为零。 -/
lemma wedgeCovectors_eq_zero_of_eq
    (L : ι → E →L[𝕜] 𝕜) (i j : ι)
    (h : L i = L j) (hne : i ≠ j) :
    wedgeCovectors 𝕜 E L = 0 :=
  ContinuousAlternatingMap.ext fun _ ↦ by
    rw [wedgeCovectors_apply_eq_det]
    exact Matrix.det_zero_of_row_eq hne (by ext; simp [h])

/-- 含有零余向量的楔积为零。 -/
lemma wedgeCovectors_update_zero
    (L : ι → E →L[𝕜] 𝕜) (i : ι) :
    wedgeCovectors 𝕜 E (Function.update L i 0) = 0 :=
  ContinuousAlternatingMap.ext fun _ ↦ by
    rw [wedgeCovectors_apply_eq_det]
    exact Matrix.det_eq_zero_of_row_eq_zero i fun _ ↦ by simp

/-- `ι → 𝕜` 上的标准常值体积形式。 -/
def standardVolumeForm (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (ι → 𝕜) [⋀^ι]→L[𝕜] 𝕜 :=
  wedgeCovectors 𝕜 (ι → 𝕜) ContinuousLinearMap.proj

/-- 取余向量的楔积与沿连续线性映射拉回可交换。 -/
lemma wedgeCovectors_compContinuousLinearMap
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (L : ι → F →L[𝕜] 𝕜) (T : E →L[𝕜] F) :
    wedgeCovectors 𝕜 E (fun i ↦ (L i).comp T) =
      (wedgeCovectors 𝕜 F L).compContinuousLinearMap T :=
  ContinuousAlternatingMap.ext fun _ ↦ by simp [wedgeCovectors_apply_eq_det]

omit [Fintype ι] [DecidableEq ι] in
lemma add_compContinuousLinearMap
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (a b : F [⋀^ι]→L[𝕜] 𝕜) (T : E →L[𝕜] F) :
    (a + b).compContinuousLinearMap T =
      a.compContinuousLinearMap T + b.compContinuousLinearMap T :=
  map_add (ContinuousAlternatingMap.compContinuousLinearMapₗ T) a b

omit [Fintype ι] [DecidableEq ι] in
lemma smul_compContinuousLinearMap
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (c : 𝕜) (a : F [⋀^ι]→L[𝕜] 𝕜) (T : E →L[𝕜] F) :
    (c • a).compContinuousLinearMap T = c • a.compContinuousLinearMap T :=
  map_smul (ContinuousAlternatingMap.compContinuousLinearMapₗ T) c a

variable {ι' : Type*} [Fintype ι'] [DecidableEq ι']

/-- 一组坐标余向量的乘积。 -/
def covectorProduct (I : ι → ι') :
    ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ ι' → 𝕜) 𝕜 :=
  (ContinuousMultilinearMap.mkPiAlgebra 𝕜 ι 𝕜).compContinuousLinearMap
    (fun j ↦ ContinuousLinearMap.proj (I j))

omit [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] in
@[simp] lemma covectorProduct_apply (I : ι → ι')
    (v : ι → ι' → 𝕜) :
    covectorProduct I v = ∏ j, v j (I j) := by
  simp [covectorProduct, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply]

/-- 有限乘积上的多重线性形式是其各坐标单项式之和。 -/
lemma multilinear_eq_sum_covectorProduct
    (A : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ ι' → 𝕜) 𝕜) :
    A = ∑ I : ι → ι',
      A (fun j ↦ Pi.single (I j) 1) • covectorProduct I := by
  classical
  apply ContinuousMultilinearMap.toMultilinearMap_injective
  change A.toMultilinearMap =
    ContinuousMultilinearMap.toMultilinearMapLinear
      (R' := 𝕜) (∑ I : ι → ι',
        A (fun j ↦ Pi.single (I j) 1) • covectorProduct I)
  rw [_root_.map_sum]
  simp_rw [_root_.map_smul]
  refine Module.Basis.ext_multilinear (fun _ : ι ↦ Pi.basisFun 𝕜 ι') fun v ↦ ?_
  simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single v]
  · simp [Pi.basisFun_apply]
  · intro I hI hne
    change A (fun j ↦ Pi.single (I j) 1) *
      covectorProduct I (fun j ↦ Pi.basisFun 𝕜 ι' (v j)) = 0
    rw [covectorProduct_apply]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    have hz : (Pi.basisFun 𝕜 ι' (v j)) (I j) = 0 := by
      simp [Pi.basisFun_apply, hj.symm]
    rw [Finset.prod_eq_zero (Finset.mem_univ j) hz, mul_zero]
  · simp

omit [DecidableEq ι'] in
/-- 对坐标单项式作交替化，得到相应坐标余向量的楔积。 -/
lemma alternatization_covectorProduct (I : ι → ι') :
    ContinuousMultilinearMap.alternatization (covectorProduct I) =
      wedgeCovectors 𝕜 (ι' → 𝕜) (fun j ↦ ContinuousLinearMap.proj (I j)) :=
  rfl

lemma alternatization_smul (c : 𝕜)
    (M : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) 𝕜) :
    ContinuousMultilinearMap.alternatization (c • M) =
      c • ContinuousMultilinearMap.alternatization M := by
  ext v
  simp only [ContinuousMultilinearMap.alternatization_apply_apply, _root_.smul_apply,
    ContinuousAlternatingMap.smul_apply, Finset.smul_sum, smul_comm c]

lemma alternatization_toContinuousMultilinearMap
    (A : E [⋀^ι]→L[𝕜] 𝕜) :
    ContinuousMultilinearMap.alternatization A.toContinuousMultilinearMap =
      ((Fintype.card ι).factorial : 𝕜) • A := by
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  rw [ContinuousMultilinearMap.alternatization_apply_toAlternatingMap]
  change MultilinearMap.alternatization A.toAlternatingMap.toMultilinearMap =
    ((Fintype.card ι).factorial : 𝕜) • A.toAlternatingMap
  simpa only [Nat.cast_smul_eq_nsmul] using
    AlternatingMap.coe_alternatization A.toAlternatingMap

/-- `ι' → 𝕜` 上的连续交替形式可按坐标余向量的楔积作有限展开，
展开系数由该形式在标准坐标向量上的取值给出。 -/
lemma alternating_eq_sum_wedgeCovectors [CharZero 𝕜]
    (A : (ι' → 𝕜) [⋀^ι]→L[𝕜] 𝕜) :
    A = ∑ I : ι → ι',
      (((Fintype.card ι).factorial : 𝕜)⁻¹ * A (fun j ↦ Pi.single (I j) 1)) •
        wedgeCovectors 𝕜 (ι' → 𝕜)
          (fun j ↦ ContinuousLinearMap.proj (I j)) := by
  classical
  have hM := multilinear_eq_sum_covectorProduct A.toContinuousMultilinearMap
  have hAlt := congrArg ContinuousMultilinearMap.alternatization hM
  rw [alternatization_toContinuousMultilinearMap A] at hAlt
  simp only [_root_.map_sum] at hAlt
  simp_rw [alternatization_smul, alternatization_covectorProduct] at hAlt
  change ((Fintype.card ι).factorial : 𝕜) • A =
    ∑ I : ι → ι', A (fun j ↦ Pi.single (I j) 1) •
      wedgeCovectors 𝕜 (ι' → 𝕜)
        (fun j ↦ ContinuousLinearMap.proj (I j)) at hAlt
  have hfac : ((Fintype.card ι).factorial : 𝕜) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  nth_rw 1 [← inv_smul_smul₀ hfac A]
  rw [hAlt, Finset.smul_sum]
  simp_rw [smul_smul]

/-- 在固定元组处求值是连续交替形式空间上的
连续线性泛函。 -/
def alternatingFormEvaluation (v : ι → E) :
    (E [⋀^ι]→L[𝕜] 𝕜) →L[𝕜] 𝕜 :=
  ContinuousAlternatingMap.apply 𝕜 E 𝕜 v

/-- 交替形式场按坐标余向量楔积作有限展开时的系数。 -/
def coordinateCoefficient
    (θ : (ι' → 𝕜) → (ι' → 𝕜) [⋀^ι]→L[𝕜] 𝕜)
    (I : ι → ι') (y : ι' → 𝕜) : 𝕜 :=
  ((Fintype.card ι).factorial : 𝕜)⁻¹ * θ y (fun j ↦ Pi.single (I j) 1)

omit [DecidableEq ι] in
lemma analyticOnNhd_coordinateCoefficient
    (θ : (ι' → 𝕜) → (ι' → 𝕜) [⋀^ι]→L[𝕜] 𝕜)
    {s : Set (ι' → 𝕜)} (hθ : AnalyticOnNhd 𝕜 θ s) (I : ι → ι') :
    AnalyticOnNhd 𝕜 (coordinateCoefficient θ I) s := by
  let e : ι → ι' → 𝕜 := fun j ↦ Pi.single (I j) 1
  exact ((alternatingFormEvaluation e).comp_analyticOnNhd hθ).const_smul
    (c := ((Fintype.card ι).factorial : 𝕜)⁻¹)

end ContinuousAlternatingMap

end

end OAI.Analysis.Foundations.NormedSpaceWedgeCovectors
