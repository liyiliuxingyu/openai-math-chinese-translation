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
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.RelativeHomotopyInvariance
import HodgeConjecture.Definitions.AlgebraicTopology.LocalHomology.ComplexClass
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Transvection

namespace OAI.AlgebraicTopology.LocalHomology.ComplexClassLinearInvariance

open _root_.Matrix

/-!
# 复局部类在复线性坐标变换下的不变性

可逆复矩阵可通过一条由可逆复矩阵组成的路径与单位矩阵相连。
证明利用 Mathlib 中可逆矩阵由对角矩阵和初等剪切矩阵
生成的结论。通过 `exp (t * log z)` 将各对角元与一相连，
而将初等剪切矩阵的非对角元乘以 `t`，即可将其与单位矩阵相连。

所得同痕给出去心空间对的同伦。因此，每个复线性
自同构在显式归一化的标准复局部同调类上的作用都是平凡的。
这就完成了比较全纯坐标卡所需的线性局部映射度论证，
余下的非线性步骤是用坐标卡过渡映射的导数替代该映射的芽。
-/

noncomputable section

open _root_.CategoryTheory _root_.Topology

namespace Matrix
open _root_.Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- 从单位矩阵到 `A` 的同痕，沿途的矩阵均可逆。 -/
structure ComplexIsotopyToOne (A : Matrix n n ℂ) where
  /-- 连续变化的矩阵。 -/
  path : C(unitInterval, Matrix n n ℂ)
  /-- 路径始于单位矩阵。 -/
  map_zero : path 0 = 1
  /-- 路径终止于指定矩阵。 -/
  map_one : path 1 = A
  /-- 路径上的每个矩阵都可逆。 -/
  det_ne_zero : ∀ t, (path t).det ≠ 0

namespace ComplexIsotopyToOne
open _root_.Matrix
open _root_.OAI.AlgebraicTopology.LocalHomology.ComplexClassLinearInvariance.Matrix.ComplexIsotopyToOne

/-- 逐点相乘可在代数意义上组合两个同痕。在对角矩阵与初等剪切矩阵
的归纳论证中，乘积步骤采用的就是这一构造。 -/
def mul {A B : Matrix n n ℂ}
    (hA : _root_.OAI.AlgebraicTopology.LocalHomology.ComplexClassLinearInvariance.Matrix.ComplexIsotopyToOne A) (hB : _root_.OAI.AlgebraicTopology.LocalHomology.ComplexClassLinearInvariance.Matrix.ComplexIsotopyToOne B) :
    _root_.OAI.AlgebraicTopology.LocalHomology.ComplexClassLinearInvariance.Matrix.ComplexIsotopyToOne (A * B) where
  path :=
    ⟨fun t ↦ hA.path t * hB.path t, by
      refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      simp only [Matrix.mul_apply]
      fun_prop⟩
  map_zero := by
    change hA.path 0 * hB.path 0 = 1
    rw [hA.map_zero, hB.map_zero, Matrix.one_mul]
  map_one := by
    change hA.path 1 * hB.path 1 = A * B
    rw [hA.map_one, hB.map_one]
  det_ne_zero t := by
    change (hA.path t * hB.path t).det ≠ 0
    rw [Matrix.det_mul]
    exact mul_ne_zero (hA.det_ne_zero t) (hB.det_ne_zero t)

/-- 可逆复对角矩阵与单位矩阵同痕。 -/
def diagonal (D : n → ℂ) (hD : (Matrix.diagonal D).det ≠ 0) :
    _root_.OAI.AlgebraicTopology.LocalHomology.ComplexClassLinearInvariance.Matrix.ComplexIsotopyToOne (Matrix.diagonal D) :=
  have hDi : ∀ i, D i ≠ 0 := fun i hi ↦ hD <| by
    rw [Matrix.det_diagonal]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi
  { path :=
      ⟨fun t ↦ Matrix.diagonal fun i ↦
          Complex.exp (((t : ℝ) : ℂ) * Complex.log (D i)), by
        refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
        change Continuous (fun a : unitInterval ↦ if i = j then
          Complex.exp (((a : ℝ) : ℂ) * Complex.log (D i)) else 0)
        by_cases hij : i = j
        · simp only [hij, ↓reduceIte]
          fun_prop
        · simp only [hij, ↓reduceIte]
          exact continuous_const⟩
    map_zero := by
      ext i j
      by_cases hij : i = j
      · subst j
        simp [Matrix.diagonal]
      · simp [Matrix.diagonal, hij]
    map_one := by
      ext i j
      by_cases hij : i = j
      · subst j
        simp [Matrix.diagonal, Complex.exp_log (hDi i)]
      · simp [Matrix.diagonal, hij]
    det_ne_zero := by
      intro t
      change (Matrix.diagonal (fun i ↦
        Complex.exp (((t : ℝ) : ℂ) * Complex.log (D i)))).det ≠ 0
      rw [Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Complex.exp_ne_zero _ }

/-- 通过缩放非对角元，复初等剪切矩阵与单位矩阵同痕。 -/
def transvection (t : Matrix.TransvectionStruct n ℂ) :
    _root_.OAI.AlgebraicTopology.LocalHomology.ComplexClassLinearInvariance.Matrix.ComplexIsotopyToOne t.toMatrix :=
  let P : C(unitInterval, Matrix n n ℂ) :=
    ⟨fun s ↦ Matrix.transvection t.i t.j (((s : ℝ) : ℂ) * t.c), by
      refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      change Continuous (fun a : unitInterval ↦
        (1 : Matrix n n ℂ) i j +
          if t.i = i ∧ t.j = j then ((a : ℝ) : ℂ) * t.c else 0)
      by_cases h : t.i = i ∧ t.j = j
      · simp [h]
        fun_prop
      · simp [h]
        exact continuous_const⟩
  { path := P
    map_zero := by
      change Matrix.transvection t.i t.j ((0 : ℂ) * t.c) = 1
      simp [Matrix.transvection]
    map_one := by
      change Matrix.transvection t.i t.j ((1 : ℂ) * t.c) = t.toMatrix
      simp [Matrix.TransvectionStruct.toMatrix]
    det_ne_zero := by
      intro s
      change (Matrix.transvection t.i t.j (((s : ℝ) : ℂ) * t.c)).det ≠ 0
      rw [Matrix.det_transvection_of_ne _ _ t.hij]
      exact one_ne_zero }

end ComplexIsotopyToOne

/-- 每个可逆复矩阵都通过可逆矩阵与单位矩阵同痕。

这是 `GLₙ(ℂ)` 道路连通性的一个具体表述。 -/
theorem nonempty_complexIsotopyToOne (A : Matrix n n ℂ) (hA : A.det ≠ 0) :
    Nonempty (_root_.OAI.AlgebraicTopology.LocalHomology.ComplexClassLinearInvariance.Matrix.ComplexIsotopyToOne A) := by
  apply Matrix.diagonal_transvection_induction_of_det_ne_zero
    (fun B ↦ Nonempty (_root_.OAI.AlgebraicTopology.LocalHomology.ComplexClassLinearInvariance.Matrix.ComplexIsotopyToOne B)) A hA
  · intro D hD
    exact ⟨_root_.OAI.AlgebraicTopology.LocalHomology.ComplexClassLinearInvariance.Matrix.ComplexIsotopyToOne.diagonal D hD⟩
  · intro t
    exact ⟨_root_.OAI.AlgebraicTopology.LocalHomology.ComplexClassLinearInvariance.Matrix.ComplexIsotopyToOne.transvection t⟩
  · intro B C _hB _hC hB hC
    exact ⟨hB.some.mul hC.some⟩

end Matrix

section
namespace Singular

variable (d : ℕ)

/-- 沿连续矩阵路径的矩阵与向量乘法的联合连续性。 -/
lemma continuous_complexMatrixPath_mulVec
    (H : C(unitInterval, Matrix (Fin d) (Fin d) ℂ)) :
    Continuous (fun tx : unitInterval × (Fin d → ℂ) ↦
      (H tx.1).mulVec tx.2) := by fun_prop

/-- 向量空间去掉原点后，在所得子空间上的联合连续性。 -/
lemma continuous_complexMatrixPath_mulVec_punctured
    (H : C(unitInterval, Matrix (Fin d) (Fin d) ℂ)) :
    Continuous (fun tx : unitInterval × ({0}ᶜ : Set (Fin d → ℂ)) ↦
      (H tx.1).mulVec tx.2.1) :=
  (continuous_complexMatrixPath_mulVec d H).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

/-- 矩阵定义的复仿射空间的连续自映射。 -/
def complexMatrixMap (A : Matrix (Fin d) (Fin d) ℂ) :
    TopCat.of (Fin d → ℂ) ⟶ TopCat.of (Fin d → ℂ) :=
  TopCat.ofHom ⟨A.mulVec, A.mulVecLin.continuous_of_finiteDimensional⟩

/-- 可逆复矩阵将非零向量映为非零向量。 -/
lemma complexMatrix_mulVec_ne_zero
    (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.det ≠ 0)
    (z : ({0}ᶜ : Set (Fin d → ℂ))) : A.mulVec z.1 ≠ 0 := fun hz ↦
  z.2 (A.mulVec_injective_of_det_ne_zero hA (by simpa using hz))

/-- 可逆复矩阵在原点的补集上的限制。 -/
def complexMatrixPuncturedMap (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.det ≠ 0) :
    TopCat.of ({0}ᶜ : Set (Fin d → ℂ)) ⟶ TopCat.of ({0}ᶜ : Set (Fin d → ℂ)) :=
  TopCat.ofHom
    ⟨fun z ↦ ⟨A.mulVec z.1, complexMatrix_mulVec_ne_zero d A hA z⟩,
      Continuous.subtype_mk
        (A.mulVecLin.continuous_of_finiteDimensional.comp continuous_subtype_val)
        (complexMatrix_mulVec_ne_zero d A hA)⟩

@[simp]
lemma complexMatrixMap_apply (A : Matrix (Fin d) (Fin d) ℂ) (z : Fin d → ℂ) :
    complexMatrixMap d A z = A.mulVec z := rfl

@[simp]
lemma complexMatrixPuncturedMap_apply
    (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.det ≠ 0)
    (z : ({0}ᶜ : Set (Fin d → ℂ))) :
    (complexMatrixPuncturedMap d A hA z).1 = A.mulVec z.1 := rfl

/-- 可逆复矩阵作用于复仿射空间及其去心子空间。 -/
def complexMatrixPuncturedPairMap (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.det ≠ 0) :
    _root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℂ d ⟶ _root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℂ d :=
  TopPair.ofHom (X := _root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℂ d)
    (Y := _root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℂ d)
    (complexMatrixMap d A)
    (complexMatrixPuncturedMap d A hA)
    (by
      apply TopCat.hom_ext
      ext z
      rfl)

/-- 可逆矩阵的同痕诱导出相应的去心空间对映射之间的同伦。 -/
def complexMatrixPuncturedPairHomotopy
    {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.det ≠ 0)
    (H : _root_.OAI.AlgebraicTopology.LocalHomology.ComplexClassLinearInvariance.Matrix.ComplexIsotopyToOne A) :
    TopPair.Homotopy (𝟙 (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℂ d))
      (complexMatrixPuncturedPairMap d A hA) where
  fst :=
    { toFun := fun tx ↦ (H.path tx.1).mulVec tx.2
      continuous_toFun := continuous_complexMatrixPath_mulVec d H.path
      map_zero_left := fun x ↦ by
        simp only [H.map_zero]
        exact Matrix.one_mulVec x
      map_one_left := fun x ↦ by
        simp only [H.map_one]
        rfl }
  snd :=
    { toFun := fun tx ↦
        ⟨(H.path tx.1).mulVec tx.2.1, by
          intro hz
          apply tx.2.2
          apply (H.path tx.1).mulVec_injective_of_det_ne_zero (H.det_ne_zero tx.1)
          simpa using hz⟩
      continuous_toFun := by
        apply Continuous.subtype_mk
        exact continuous_complexMatrixPath_mulVec_punctured d H.path
      map_zero_left := fun x ↦ by
        apply Subtype.ext
        simp only [H.map_zero]
        exact Matrix.one_mulVec x.1
      map_one_left := fun x ↦ by
        apply Subtype.ext
        simp only [H.map_one]
        rfl }
  w := rfl

/-- 每个可逆复矩阵在标准复局部同调类上的作用都是平凡的。
-/
theorem relativeHomologyMap_complexMatrix_standardComplexLocalClass
    (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.det ≠ 0) :
    _root_.OAI.AlgebraicTopology.Singular.CohomologyTo.relativeHomologyMap ℚ (2 * d) (complexMatrixPuncturedPairMap d A hA)
        (_root_.OAI.AlgebraicTopology.LocalHomology.ComplexClass.Singular.standardComplexLocalClass ℚ d) =
      _root_.OAI.AlgebraicTopology.LocalHomology.ComplexClass.Singular.standardComplexLocalClass ℚ d := by
  let H := (_root_.OAI.AlgebraicTopology.LocalHomology.ComplexClassLinearInvariance.Matrix.nonempty_complexIsotopyToOne A hA).some
  have h := (_root_.OAI.AlgebraicTopology.Singular.RelativeHomotopyInvariance.TopPair.Homotopy.relativeHomologyMap_apply_eq (R := ℚ) (complexMatrixPuncturedPairHomotopy d hA H)) (2 * d) (_root_.OAI.AlgebraicTopology.LocalHomology.ComplexClass.Singular.standardComplexLocalClass ℚ d)
  simpa using h.symm

end Singular
end

end

end OAI.AlgebraicTopology.LocalHomology.ComplexClassLinearInvariance
