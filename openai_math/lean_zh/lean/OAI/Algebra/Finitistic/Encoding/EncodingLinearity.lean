import OAI.Algebra.Finitistic.Encoding.EncodingGenerators
import Mathlib.Algebra.Algebra.Tower
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
noncomputable section
namespace LittleFinitistic.EncodingLinearity
open QuadraticEncoding
universe u v w
variable {k : Type u} [Field k] {d t : ℕ} (P : Relations k d t)
variable {M : Type v} {N : Type w} [AddCommGroup M] [AddCommGroup N]
  [Module k M] [Module k N] [Module (B P) M] [Module (B P) N]
  [IsScalarTower k (B P) M] [IsScalarTower k (B P) N]

/-- 作用与指定线性映射可交换的元素构成子代数。 -/
def intertwining (f : M →ₗ[k] N) : Subalgebra k (B P) where
  carrier := {b | ∀ x, f (b • x) = b • f x}
  zero_mem' := by intro x; simp only [zero_smul, map_zero]
  one_mem' := by intro x; simp only [one_smul]
  add_mem' := by
    intro a b ha hb x
    simp only [add_smul, map_add]
    rw [ha x, hb x]
  mul_mem' := by
    intro a b ha hb x
    simp only [mul_smul]
    rw [ha (b • x), hb x]
  algebraMap_mem' := by intro c x; simp only [IsScalarTower.algebraMap_smul, map_smul]

/-- 由实际的三个顶点和两个有限箭头列表上的作用可推出完整的 B-线性。
长度为二的路径的作用无需附加假设。 -/
theorem map_smul (f : M →ₗ[k] N)
    (hv : ∀ i x, f (ThreeVertexAlgebra.vertex (composition P) i • x) =
      ThreeVertexAlgebra.vertex (composition P) i • f x)
    (h01 : ∀ a x, f (arrow01 P a • x) = arrow01 P a • f x)
    (h12 : ∀ a x, f (arrow12 P a • x) = arrow12 P a • f x)
    (b : B P) (x : M) : f (b • x) = b • f x := by
  have h := EncodingGenerators.eq_top P (intertwining P f) hv h01 h12
  have hb : b ∈ intertwining P f := by rw [h]; trivial
  exact hb x

/-- 将原来的 k-线性映射提升为模映射，所有取值保持不变。 -/
def linearMap (f : M →ₗ[k] N)
    (hv : ∀ i x, f (ThreeVertexAlgebra.vertex (composition P) i • x) =
      ThreeVertexAlgebra.vertex (composition P) i • f x)
    (h01 : ∀ a x, f (arrow01 P a • x) = arrow01 P a • f x)
    (h12 : ∀ a x, f (arrow12 P a • x) = arrow12 P a • f x) : M →ₗ[B P] N where
  toFun := f
  map_add' := f.map_add
  map_smul' := map_smul P f hv h01 h12

/-- 保持有限组生成元作用的向量空间同构可提升为
B-模同构，其正向函数和逆函数与原来的完全相同。 -/
def linearEquiv (f : M ≃ₗ[k] N)
    (hv : ∀ i x, f (ThreeVertexAlgebra.vertex (composition P) i • x) =
      ThreeVertexAlgebra.vertex (composition P) i • f x)
    (h01 : ∀ a x, f (arrow01 P a • x) = arrow01 P a • f x)
    (h12 : ∀ a x, f (arrow12 P a • x) = arrow12 P a • f x) : M ≃ₗ[B P] N :=
  { linearMap P f.toLinearMap hv h01 h12, f.toEquiv with }
end LittleFinitistic.EncodingLinearity

end

end OAI
