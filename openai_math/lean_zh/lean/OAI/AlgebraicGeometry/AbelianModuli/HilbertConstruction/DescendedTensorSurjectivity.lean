import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.DescendedTensorMapComparison
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 下降后的张量映射的满射性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.DescendedTensorSurjectivity

noncomputable section

/-! 与系数相容的映射经迭代基变换后恢复满射性。 -/

open TensorProduct

universe u

theorem descended_tensorMap_surjective
    {C R A B : Type u} [CommRing C] [CommRing R] [CommRing A] [CommRing B]
    [Algebra C R] [Algebra C A] [Algebra C B]
    (D : Subalgebra C R) (φ : R ⊗[C] A →ₐ[R] R ⊗[C] B)
    (ψ : D ⊗[C] A →ₐ[D] D ⊗[C] B)
    (h : ∀ x, Coefficient.TensorMaps.coefficientTensorMap D (ψ x) = φ (Coefficient.TensorMaps.coefficientTensorMap D x))
    (hφ : Function.Surjective φ) :
    Function.Surjective (Algebra.TensorProduct.map (AlgHom.id R R) ψ) := by
  let eA := Coefficient.BaseChangeComparison.coefficientBaseChangeIso (A := A) D
  let eB := Coefficient.BaseChangeComparison.coefficientBaseChangeIso (A := B) D
  have hw (x : R ⊗[D] (D ⊗[C] A)) :
      eB (Algebra.TensorProduct.map (AlgHom.id R R) ψ x) = φ (eA x) :=
    DFunLike.congr_fun (DescendedTensorMapComparison.descended_tensorMap_comparison D φ ψ h) x
  intro y
  obtain ⟨x, hx⟩ := hφ (eB y)
  refine ⟨eA.symm x, eB.injective ?_⟩
  rw [hw, eA.apply_symm_apply, hx]

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.DescendedTensorSurjectivity
