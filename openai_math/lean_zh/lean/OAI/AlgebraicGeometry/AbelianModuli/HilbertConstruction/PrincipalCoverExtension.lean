import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Flat.PrincipalCoverDescent
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 主开覆盖的扩张 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.PrincipalCoverExtension

noncomputable section

/-! 下降后的主开覆盖在进一步扩张系数后仍为覆盖。 -/

open TensorProduct

universe u v

theorem principal_cover_coefficient_mono
    {C R A : Type u} [CommRing C] [CommRing R] [CommRing A]
    [Algebra C R] [Algebra C A] {D E : Subalgebra C R} (h : D ≤ E)
    {ι : Type v} (f : ι → A)
    (hf : Ideal.span (Set.range (fun i => (1 : D) ⊗ₜ[C] f i)) = ⊤) :
    Ideal.span (Set.range (fun i => (1 : E) ⊗ₜ[C] f i)) = ⊤ := by
  have heq := congrArg (Ideal.map (Coefficient.TensorMaps.coefficientTensorInclusion (B := A) h).toRingHom) hf
  rw [Ideal.map_span, Ideal.map_top, ← Set.range_comp] at heq
  exact heq

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.PrincipalCoverExtension
