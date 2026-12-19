import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Matrix.ChartBaseChange
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 子模的基变换 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Chart.SubmoduleBaseChange

noncomputable section

/-! 标量扩张与在相容的环境空间同构下取逆像可交换。 -/

universe u v w t

variable {R : Type u} {B : Type v} [Ring R] [Ring B]
  {U : Type w} {V : Type t} [AddCommGroup U] [AddCommGroup V] [Module R U] [Module B V]

/-- 扩张定义子模与作相容的环境空间坐标变换可交换。 -/
theorem span_image_comap_equiv {φ : R →+* B} (f : U →ₛₗ[φ] V)
    (e : U ≃ₗ[R] U) (d : V ≃ₗ[B] V) (h : ∀ x, f (e x) = d (f x)) (N : Submodule R U) :
    Submodule.span B (f '' (N.comap e.toLinearMap : Set U)) =
      (Submodule.span B (f '' (N : Set U))).comap d.toLinearMap := by
  apply Submodule.map_injective_of_injective d.injective
  rw [Submodule.map_comap_eq_of_surjective d.surjective, Submodule.map_span]
  congr 1
  ext y
  constructor
  · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨e x, hx, h x⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨f (e.symm x), ⟨e.symm x, ?_, rfl⟩, ?_⟩
    · change e (e.symm x) ∈ N
      simpa using hx
    · exact (h (e.symm x)).symm.trans (congrArg f (e.apply_symm_apply x))

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Chart.SubmoduleBaseChange
