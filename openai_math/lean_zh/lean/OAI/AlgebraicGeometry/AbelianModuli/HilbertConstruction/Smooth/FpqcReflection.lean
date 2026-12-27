import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # fpqc 换基对光滑性的反映 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Smooth.FpqcReflection

noncomputable section

/-! 沿满射、平坦且拟紧的基底态射作实际的笛卡尔恢复可反映光滑性。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

theorem smooth_of_isPullback_fpqc
    {X Y S T : Scheme.{u}} (q : Y ⟶ X) (p : Y ⟶ T) (f : X ⟶ S) (c : T ⟶ S)
    (h : IsPullback q p f c) [Surjective c] [Flat c] [QuasiCompact c] [Smooth p] : Smooth f :=
  MorphismProperty.of_isPullback_of_descendsAlong (P := @Smooth)
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) h.flip
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ inferInstance

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Smooth.FpqcReflection
