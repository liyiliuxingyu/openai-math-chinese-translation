import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ConcreteAffineSurjectionModels
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 具体的仿射闭嵌入模型 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ConcreteAffineClosedModels

noncomputable section

/-! 通过满射坐标映射的下降，可以在有限多个系数上得到实际的仿射坐标图闭嵌入。 -/

open TensorProduct _root_.CategoryTheory _root_.AlgebraicGeometry

universe u v

theorem exists_common_flat_closedImmersion_models
    {C R : Type u} [CommRing C] [CommRing R] [Algebra C R]
    {I : Type v} [Finite I] (A B : I → Type u)
    [∀ i, CommRing (A i)] [∀ i, CommRing (B i)]
    [∀ i, Algebra C (A i)] [∀ i, Algebra C (B i)]
    [∀ i, Algebra.FiniteType C (A i)] [∀ i, Algebra.FiniteType C (B i)]
    [∀ i, Module.Flat C (B i)]
    (φ : ∀ i, R ⊗[C] A i →ₐ[R] R ⊗[C] B i) (hφ : ∀ i, Function.Surjective (φ i))
    (E : Subalgebra C R) (hE : E.FG) :
    ∃ D : Subalgebra C R, E ≤ D ∧ D.FG ∧
      ∃ ψ : ∀ i, D ⊗[C] A i →ₐ[D] D ⊗[C] B i,
        (∀ i x, Coefficient.TensorMaps.coefficientTensorMap D (ψ i x) = φ i (Coefficient.TensorMaps.coefficientTensorMap D x)) ∧
        ∃ F : Subalgebra D R, F.FG ∧
          ∀ i, IsClosedImmersion (Spec.map (CommRingCat.ofHom
            (R := F ⊗[D] (D ⊗[C] A i)) (S := F ⊗[D] (D ⊗[C] B i))
            (Algebra.TensorProduct.map (AlgHom.id F F) (ψ i)).toRingHom)) := by
  obtain ⟨D, hED, hD, ψ, hψ, F, hF, hf⟩ := ConcreteAffineSurjectionModels.exists_common_flat_surjective_models A B φ hφ E hE
  exact ⟨D, hED, hD, ψ, hψ, F, hF, fun i => IsClosedImmersion.spec_of_surjective _ (hf i)⟩

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ConcreteAffineClosedModels
