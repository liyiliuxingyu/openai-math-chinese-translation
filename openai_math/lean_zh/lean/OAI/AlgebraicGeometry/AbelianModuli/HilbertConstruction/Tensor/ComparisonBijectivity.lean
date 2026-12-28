import Mathlib.LinearAlgebra.TensorProduct.Map
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 比较映射的双射性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Tensor.ComparisonBijectivity

noncomputable section

/-! 在纯张量上交换的方块通过源端的线性等价和目标端的加性等价传递双射性。 -/

universe u

theorem tensorComparison_bijective_of_pure_square
    {R B V V' W W' : Type u} [CommRing R]
    [AddCommGroup B] [Module R B] [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R V']
    [AddCommGroup W] [Module R W] [AddCommGroup W'] [Module R W']
    (F : TensorProduct R B V →ₗ[R] W) (G : TensorProduct R B V' →ₗ[R] W')
    (e : V ≃ₗ[R] V') (ψ : W' →+ W) (hψ : Function.Bijective ψ) (hG : Function.Bijective G)
    (h : ∀ (b : B) (v : V), ψ (G (b ⊗ₜ[R] e v)) = F (b ⊗ₜ[R] v)) : Function.Bijective F := by
  let E := TensorProduct.congr (LinearEquiv.refl R B) e
  have hh : (F : TensorProduct R B V → W) = fun z => ψ (G (E z)) := by
    funext z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul b v =>
      simpa only [E, TensorProduct.congr_tmul, LinearEquiv.refl_apply] using (h b v).symm
  rw [hh]
  exact hψ.comp (hG.comp E.bijective)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Tensor.ComparisonBijectivity
