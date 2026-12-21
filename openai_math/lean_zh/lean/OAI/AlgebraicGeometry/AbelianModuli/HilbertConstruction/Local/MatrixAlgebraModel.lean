import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.RankOneAlgebraRetraction
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Matrix.KernelBaseChangeDimension
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 矩阵代数模型 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Local.MatrixAlgebraModel

noncomputable section

/-! 若一个局部代数的单位映射分裂，且它有一个有限矩阵模型，该模型在剩余域上的核的维数至多为一，则这个代数就是它的系数环。无须要求所选模型具有自然性。 -/

universe u

theorem localMatrixModel_algebraMap_bijective
    {R A : Type u} [CommRing R] [IsLocalRing R] [CommRing A] [Algebra R A]
    {μ ν : Type u} [Fintype μ] [Fintype ν] [DecidableEq μ]
    (B : Matrix ν μ R) (e : A ≃ₗ[R] (Matrix.toLin' B).ker)
    (σ : A →ₗ[R] R) (hσ : σ 1 = 1)
    (h : Module.finrank (IsLocalRing.ResidueField R)
      (Matrix.toLin' (B.map (algebraMap R (IsLocalRing.ResidueField R)))).ker ≤ 1) :
    Function.Bijective (algebraMap R A) := by
  obtain ⟨φ, hφ⟩ := HilbertConstruction.Matrix.KernelBaseChangeDimension.localMatrixKernel_exists_scalar_embedding B h
  exact RankOneAlgebraRetraction.algebraMap_bijective_of_linearEmbedding σ (φ.comp e.toLinearMap) hσ
    (hφ.comp e.injective)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Local.MatrixAlgebraModel
