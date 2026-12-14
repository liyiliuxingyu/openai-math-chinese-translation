import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ContractedAmpleFiniteness
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 有理纤维的有限性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Ample.RationalFiberFiniteness

noncomputable section

/-! 拉回丰沛的固有映射的有理纤维只有有限多个点。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {K : Type u} [Field K] [IsAlgClosed K] {Y Z : Scheme.{u}}

theorem ample_pullback_rationalFiber_finite (f : Y ⟶ Z) [IsProper f]
    (a : Spec (.of K) ⟶ Z) [IsClosedImmersion a] (L : Line.Bundles.LineBundle Z)
    (hL : (L.pullback f).IsAmple) : Finite (Limits.pullback f a : Scheme.{u}) := by
  let p : Limits.pullback f a ⟶ Spec (.of K) := Limits.pullback.snd f a
  have : IsProper p := inferInstanceAs (IsProper (Limits.pullback.snd f a))
  have : CompactSpace (Limits.pullback f a : Scheme.{u}) := (quasiCompact_iff_compactSpace p).mp inferInstance
  have : IsNoetherian (Limits.pullback f a) := { __ := LocallyOfFiniteType.isLocallyNoetherian p }
  exact ContractedAmpleFiniteness.contracted_ample_noetherian_finite p f (Limits.pullback.fst f a) a Limits.pullback.condition L hL

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Ample.RationalFiberFiniteness
