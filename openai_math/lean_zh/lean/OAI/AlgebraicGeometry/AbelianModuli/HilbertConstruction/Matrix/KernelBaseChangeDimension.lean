import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Matrix.KernelDimensionOpen
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Local.KernelScalarEmbedding
import Mathlib.RingTheory.TensorProduct.Free
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 基变换后的核维数 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Matrix.KernelBaseChangeDimension

noncomputable section

/-! 将矩阵作系数扩张，可以算出实际作基变换后所得线性映射的核维数。因而，若剩余域上的核维数至多为一，就能将原局部环上的矩阵核线性嵌入该局部环。 -/

universe u

variable {R : Type u} [CommRing R]
variable {μ ν : Type u} [Fintype μ] [Fintype ν] [DecidableEq μ] [DecidableEq ν]

omit [DecidableEq ν] in
theorem matrixKernel_baseChange_finrank {K : Type u} [Field K] [Algebra R K] (B : Matrix ν μ R) :
    Module.finrank K ((Matrix.toLin' B).baseChange K).ker =
      Module.finrank K (Matrix.toLin' (B.map (algebraMap R K))).ker := by
  let bm := Algebra.TensorProduct.basis K (Pi.basisFun R μ)
  let bn := Algebra.TensorProduct.basis K (Pi.basisFun R ν)
  have hb : LinearMap.toMatrix bm bn ((Matrix.toLin' B).baseChange K) = B.map (algebraMap R K) := by
    rw [LinearMap.toMatrix_baseChange]
    congr 1
    exact LinearMap.toMatrix_toLin (Pi.basisFun R μ) (Pi.basisFun R ν) B
  have hr : (B.map (algebraMap R K)).rank = Module.finrank K ((Matrix.toLin' B).baseChange K).range := by
    rw [Matrix.rank_eq_finrank_range_toLin _ bn bm, ← hb, Matrix.toLin_toMatrix]
  have h₁ := LinearMap.finrank_range_add_finrank_ker ((Matrix.toLin' B).baseChange K)
  rw [Module.finrank_eq_card_basis bm] at h₁
  have h₂ := KernelDimensionOpen.field_matrix_kernel_dimension_add_rank (B.map (algebraMap R K))
  omega

omit [DecidableEq ν] in
theorem localMatrixKernel_exists_scalar_embedding [IsLocalRing R] (B : Matrix ν μ R)
    (h : Module.finrank (IsLocalRing.ResidueField R)
      (Matrix.toLin' (B.map (algebraMap R (IsLocalRing.ResidueField R)))).ker ≤ 1) :
    ∃ φ : (Matrix.toLin' B).ker →ₗ[R] R, Function.Injective φ := by
  apply Local.KernelScalarEmbedding.localKernel_exists_scalar_embedding
  rw [matrixKernel_baseChange_finrank]
  exact h

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Matrix.KernelBaseChangeDimension
