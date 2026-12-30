import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Intrinsic.EmbeddingSigns
import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.EmbeddedLinearGroup
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 紧嵌入处的 Hodge 分量 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.CompactHodgeParts.IntrinsicHermitianMarking

noncomputable section

/-! 在紧嵌入处，给定的极端 李代数秩迫使 Hodge 直和项为零或为
整个坐标空间。在相应嵌入下，任一线性同构都保持具有相同
极端秩的直和项。 -/

variable {E : Type} [Field E] [NumberField E] [Algebra ℚ E]
    {g N : ℕ} {δ : Fin g → ℕ}
    (A : HilbertConstruction.PolarizationData.PolarizedAbelianWithFullLevel g δ N Foundations.Scheme.ProjectiveSpace.complexBase)
    (ρ : ActionData.IntegralAction (NumberField.RingOfIntegers E) A.abelian)
    (s : ℕ) (hs : 0 < s) (hg : g = 3 * s) (hdegree : Module.finrank ℚ E = 2 * s)
    (τ : E →ₐ[ℚ] ℂ)

theorem nativePositivePart_eq_top_of_rank_zero
    (hr : LieRanks.HasLieRank A.abelian ρ (τ.toRingHom.comp (algebraMap (NumberField.RingOfIntegers E) E)) 0) :
    Intrinsic.EmbeddingSigns.IntrinsicHermitianMarking.nativeHermitianPositivePart A ρ s hs hg hdegree τ = ⊤ :=
  Submodule.eq_top_of_finrank_eq
    ((Intrinsic.EmbeddingSigns.IntrinsicHermitianMarking.nativeHermitianPositivePart_finrank A ρ s hs hg hdegree τ hr).trans (Module.finrank_fin_fun ℂ).symm)

theorem nativePositivePart_eq_bot_of_rank_three
    (hr : LieRanks.HasLieRank A.abelian ρ (τ.toRingHom.comp (algebraMap (NumberField.RingOfIntegers E) E)) 3) :
    Intrinsic.EmbeddingSigns.IntrinsicHermitianMarking.nativeHermitianPositivePart A ρ s hs hg hdegree τ = ⊥ :=
  Submodule.finrank_eq_zero.mp (Intrinsic.EmbeddingSigns.IntrinsicHermitianMarking.nativeHermitianPositivePart_finrank A ρ s hs hg hdegree τ hr)

theorem nativePositivePart_map_of_extreme_ranks
    (B : HilbertConstruction.PolarizationData.PolarizedAbelianWithFullLevel g δ N Foundations.Scheme.ProjectiveSpace.complexBase)
    (σ : ActionData.IntegralAction (NumberField.RingOfIntegers E) B.abelian)
    (u : (Fin 3 → E) ≃ₗ[E] (Fin 3 → E)) {r : ℕ} (hr : r = 0 ∨ r = 3)
    (hA : LieRanks.HasLieRank A.abelian ρ (τ.toRingHom.comp (algebraMap (NumberField.RingOfIntegers E) E)) r)
    (hB : LieRanks.HasLieRank B.abelian σ (τ.toRingHom.comp (algebraMap (NumberField.RingOfIntegers E) E)) r) :
    (Intrinsic.EmbeddingSigns.IntrinsicHermitianMarking.nativeHermitianPositivePart A ρ s hs hg hdegree τ).map
      (Matrix.toLin' ((LinearMap.toMatrix' u.toLinearMap).map τ)) =
        Intrinsic.EmbeddingSigns.IntrinsicHermitianMarking.nativeHermitianPositivePart B σ s hs hg hdegree τ := by
  rcases hr with rfl | rfl
  · rw [nativePositivePart_eq_top_of_rank_zero A ρ s hs hg hdegree τ hA,
      nativePositivePart_eq_top_of_rank_zero B σ s hs hg hdegree τ hB, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr (EmbeddedLinearGroup.embeddedLinearIso u τ).surjective
  · rw [nativePositivePart_eq_bot_of_rank_three A ρ s hs hg hdegree τ hA,
      nativePositivePart_eq_bot_of_rank_three B σ s hs hg hdegree τ hB, Submodule.map_bot]

end

end OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.CompactHodgeParts.IntrinsicHermitianMarking
