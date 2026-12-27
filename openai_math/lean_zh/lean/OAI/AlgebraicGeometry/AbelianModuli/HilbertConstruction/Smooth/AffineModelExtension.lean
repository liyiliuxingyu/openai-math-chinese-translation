import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Smooth.AffineModels
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 仿射模型的扩张 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Smooth

noncomputable section

/-! 一个光滑仿射模型可以扩张到任意更大的有限生成系数子代数上。 -/

open TensorProduct

universe u

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]

def AffineModels.SmoothAffineModel.extend (M : AffineModels.SmoothAffineModel R A) (D : Subalgebra ℤ R) [Algebra.FiniteType ℤ D]
    (h : M.coefficients ≤ D) : AffineModels.SmoothAffineModel R A := by
  let : Algebra M.coefficients D := (Subalgebra.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower M.coefficients D R := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact {
    coefficients := D
    finiteType := inferInstance
    algebra := CommAlgCat.of D (D ⊗[M.coefficients] M.algebra)
    smooth := inferInstance
    recovery := M.recovery.trans
      (Algebra.TensorProduct.cancelBaseChange M.coefficients D R R M.algebra).symm }

@[simp] theorem AffineModels.SmoothAffineModel.extend_coefficients (M : AffineModels.SmoothAffineModel R A) (D : Subalgebra ℤ R)
    [Algebra.FiniteType ℤ D] (h : M.coefficients ≤ D) : (M.extend D h).coefficients = D := rfl

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Smooth
