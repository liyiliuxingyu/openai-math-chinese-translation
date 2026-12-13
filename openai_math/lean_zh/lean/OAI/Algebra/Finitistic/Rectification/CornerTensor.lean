import OAI.Algebra.Finitistic.Rectification.CornerProjection
import OAI.Algebra.Finitistic.Rectification.TensorProjection
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
noncomputable section
open scoped TensorProduct

namespace LittleFinitistic.CornerTensor
open ThreeVertexAlgebra CornerSpaces CornerProjection TensorProjection
attribute [local instance] ExternalTensor.rightModule ExternalTensor.bimodule
universe u v
variable {k V W U : Type u} [Field k]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup U] [Module k U]
variable (μ : W →ₗ[k] V →ₗ[k] U)
variable (N : Type v) [AddCommGroup N] [Module k N]
  [Module (ThreeVertexAlgebra μ)ᵐᵒᵖ N] [IsScalarTower k (ThreeVertexAlgebra μ)ᵐᵒᵖ N]

/-- 具体的角空间张量积就是诱导列的不动子模。 -/
def cornerTensorEquiv (i j : Fin 3) :
    (corner μ i j ⊗[k] N) ≃ₗ[(ThreeVertexAlgebra μ)ᵐᵒᵖ]
    TensorProjection.fixed (B := ThreeVertexAlgebra μ) (N := N) (projection μ i j) :=
  (rightCongr (B := ThreeVertexAlgebra μ) (N := N) (rangeEquiv μ i j).symm).trans
    (imageTensorEquiv (B := ThreeVertexAlgebra μ) (N := N)
      (projection μ i j) (projection_idempotent μ i j))

/-- 此不动空间的定义使用了原来顶点在该列上的左作用。 -/
theorem fixed_iff_left_action (i j : Fin 3)
    (x : ExternalTensor.Column k (ThreeVertexAlgebra μ) N (vertex μ j)) :
    x ∈ TensorProjection.fixed (B := ThreeVertexAlgebra μ) (projection μ i j) ↔
      vertex μ i • x = x := by
  rw [TensorProjection.mem_fixed]
  have h : rightMap (B := ThreeVertexAlgebra μ) (projection μ i j) x = vertex μ i • x := by
    induction x using TensorProduct.inductionOn with
    | tmul m n => rfl
    | add x y hx hy => simp_all [smul_add]
  rw [h]

/-- 对实际的外侧作用而言，标量张量乘法是右 B-线性的。 -/
def scalarTensorEquiv : (k ⊗[k] N) ≃ₗ[(ThreeVertexAlgebra μ)ᵐᵒᵖ] N where
  __ := (TensorProduct.lid k N).toAddEquiv
  map_smul' c x := by
    induction x using TensorProduct.inductionOn with
    | tmul r n =>
      change r • (c • n) = c • (r • n)
      exact smul_comm r c n
    | add x y hx hy => simp_all [smul_add]

/-- 相应诱导列在其自身顶点处的对角分量恰为 N。 -/
def diagonalColumnEquiv (i : Fin 3) :
    TensorProjection.fixed (B := ThreeVertexAlgebra μ) (N := N) (projection μ i i)
      ≃ₗ[(ThreeVertexAlgebra μ)ᵐᵒᵖ] N :=
  (cornerTensorEquiv μ N i i).symm.trans
    ((rightCongr (B := ThreeVertexAlgebra μ) (N := N) (diagonalEquiv μ i)).trans
      (scalarTensorEquiv μ N))
end LittleFinitistic.CornerTensor

end

end OAI
