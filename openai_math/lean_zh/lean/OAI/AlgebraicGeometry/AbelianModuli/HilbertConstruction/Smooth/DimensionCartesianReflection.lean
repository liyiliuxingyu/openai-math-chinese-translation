import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Smooth.DimensionLocalCharts
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 笛卡尔换基对维数的反映 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Smooth.DimensionCartesianReflection

noncomputable section

/-! 设原族光滑。若一次笛卡尔换基后具有固定的光滑相对维数，则在原来源概形上该换基所覆盖的每一点，原族也具有这一光滑相对维数。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

local instance dimensionReflectionSourceLocal (g : ℕ) :
    IsZariskiLocalAtSource (@SmoothOfRelativeDimension g : MorphismProperty Scheme.{u}) :=
  HasRingHomProperty.instIsZariskiLocalAtSource
    (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension g))

theorem smoothDimension_cartesian_source_mem
    {X Y S T : Scheme.{u}} (q : Y ⟶ X) (p : Y ⟶ T) (f : X ⟶ S) (c : T ⟶ S)
    (h : IsPullback q p f c) [Smooth f] (g : ℕ) [SmoothOfRelativeDimension g p] (y : Y) :
    q y ∈ Proper.SmoothDimensionOpen.smoothDimensionSourceOpen f g := by
  obtain ⟨n, V, hy, hn⟩ := DimensionLocalCharts.smooth_exists_sourceOpen_relativeDimension f (q y)
  let W := q ⁻¹ᵁ V
  have hpb : IsPullback (q ∣_ V) (W.ι ≫ p) (V.ι ≫ f) c :=
    (isPullback_morphismRestrict q V).paste_vert h
  have : SmoothOfRelativeDimension n (W.ι ≫ p) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange n).of_isPullback hpb hn
  have : SmoothOfRelativeDimension g (W.ι ≫ p) :=
    IsZariskiLocalAtSource.comp (P := @SmoothOfRelativeDimension g) inferInstance W.ι
  have hng : n = g := RelativeDimensionUniqueness.smoothRelativeDimension_unique (W.ι ≫ p) n g ⟨y, hy⟩
  subst n
  exact (Proper.SmoothDimensionOpen.smoothDimensionSourceOpen_iff f g V).mp hn hy

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Smooth.DimensionCartesianReflection
