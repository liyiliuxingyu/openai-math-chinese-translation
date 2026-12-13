-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import HodgeConjecture.Variants
import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.LinearAlgebra.TensorProduct.Tower

namespace OAI.AlgebraicGeometry.ComplexMultiplication.Definitions

open scoped OAI.AlgebraicGeometry.Hodge.Filtration.ComplexPoint

/-!
# 几何有理上同调 H¹ 上的复乘

这里采用 `HodgeConjecture` 中的 Hodge 滤过和上同调。
每个 CM 域因子作用在有理 H¹ 中与之对应的秩一直和项上。
-/

noncomputable section

open _root_.CategoryTheory _root_.AlgebraicGeometry OAI.AlgebraicGeometry.ComplexPoint
open scoped TensorProduct

section

/-- 将逐坐标乘法转移到有理向量空间上所得的作用。 -/
def diagonalAction {V : Type*} [AddCommGroup V] [Module ℚ V]
    {ι : Type*} (K : ι → Type) [∀ i, Field (K i)] [∀ i, Algebra ℚ (K i)]
    (e : V ≃ₗ[ℚ] ((i : ι) → K i)) (a : (i : ι) → K i) : Module.End ℚ V :=
  e.symm.toLinearMap ∘ₗ LinearMap.mul ℚ ((i : ι) → K i) a ∘ₗ e.toLinearMap

variable (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]

/-- 将几何上的有理上同调与 de Rham 上同调之间的比较映射扩张到复系数。 -/
def h1Comparison : ℂ ⊗[ℚ] H^1(X; ℚ) →ₗ[ℚ] H_dR^1(X) :=
  TensorProduct.lift
    ((Algebra.lsmul ℚ ℚ H_dR^1(X)).toLinearMap.compl₂
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldToDeRhamCohomologyLinear ℚ X 1))

/-- 复乘是指有理 H¹ 分解为有限个 CM 数域上的秩一向量空间的直和，
并且这些数域的对角作用保持几何上的全纯 Hodge 滤过。
不同直和项所对应的数域可以不同。 -/
structure CMH1Data where
  factors : ℕ
  field : Fin factors → Type
  [fieldStructure : ∀ i, Field (field i)]
  [numberField : ∀ i, NumberField (field i)]
  [cmField : ∀ i, NumberField.IsCMField (field i)]
  model : H^1(X; ℚ) ≃ₗ[ℚ] ((i : Fin factors) → field i)
  preserves_hodgeFiltration : ∀ (a : (i : Fin factors) → field i)
      (z : ℂ ⊗[ℚ] H^1(X; ℚ)),
    h1Comparison X z ∈ _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hodgeFiltrationComplexSubmodule X 1 1 →
    h1Comparison X
        (TensorProduct.map LinearMap.id (diagonalAction field model a) z) ∈
      _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hodgeFiltrationComplexSubmodule X 1 1

attribute [instance] CMH1Data.fieldStructure CMH1Data.numberField CMH1Data.cmField

/-- 几何 H¹ 上复乘数据的存在性。 -/
def HasComplexMultiplication : Prop := Nonempty (CMH1Data X)

end

end

end OAI.AlgebraicGeometry.ComplexMultiplication.Definitions
