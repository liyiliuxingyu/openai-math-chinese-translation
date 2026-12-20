import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Iterated.AffineModelRecovery
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 光滑模型 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Iterated.SmoothModel

noncomputable section

/-! 在显式的迭代模型中，经过两次系数扩张仍保持光滑性。 -/

open TensorProduct

universe u

theorem iteratedCoefficientAlgebra_smooth
    {C R A₀ : Type u} [CommRing C] [CommRing R] [CommRing A₀]
    [Algebra C R] [Algebra C A₀] [Algebra.Smooth C A₀]
    (D : Subalgebra C R) (F : Subalgebra D R) :
    Algebra.Smooth F (AffineModelRecovery.iteratedCoefficientAlgebra (A₀ := A₀) D F) := by
  change Algebra.Smooth F (F ⊗[D] (D ⊗[C] A₀))
  infer_instance

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Iterated.SmoothModel
