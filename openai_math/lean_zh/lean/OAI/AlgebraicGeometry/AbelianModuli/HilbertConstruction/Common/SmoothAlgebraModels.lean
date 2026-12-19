import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Common.SmoothAffineModels
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 光滑代数模型 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Common.SmoothAlgebraModels

noncomputable section

/-! 通过共同的光滑模型，可将全部坐标图的代数表示为同一系数环上的代数。 -/

open TensorProduct _root_.CategoryTheory

universe u v

theorem exists_common_smooth_algebra_models
    (R : Type u) [CommRing R] {ι : Type v} [Finite ι]
    (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]
    [∀ i, Algebra.Smooth R (A i)]
    (C : Subalgebra ℤ R) [Algebra.FiniteType ℤ C] :
    ∃ D : Subalgebra ℤ R, C ≤ D ∧ Algebra.FiniteType ℤ D ∧ IsNoetherianRing D ∧
      ∃ B : ι → CommAlgCat.{u} D,
        (∀ i, Algebra.Smooth D (B i)) ∧
        ∀ i, Nonempty (A i ≃ₐ[R] R ⊗[D] B i) := by
  obtain ⟨D, hCD, hD, hn, M, hM⟩ := SmoothAffineModels.exists_common_smoothAffineModels R A C
  have hB (i : ι) : ∃ B : CommAlgCat.{u} D,
      Algebra.Smooth D B ∧ Nonempty (A i ≃ₐ[R] R ⊗[D] B) := by
    rw [← hM i]
    exact ⟨(M i).algebra, (M i).smooth, ⟨(M i).recovery⟩⟩
  choose B hs he using hB
  exact ⟨D, hCD, hD, hn, B, hs, he⟩

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Common.SmoothAlgebraModels
