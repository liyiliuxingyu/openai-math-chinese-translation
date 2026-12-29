import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.RingTheory.Etale.Descent
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 非分歧性的平坦下降 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.UnramifiedFlatDescent

noncomputable section

/-! 利用实际微分模的下降可知，形式非分歧性沿忠实平坦且拟紧的概形基变换下降。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
universe u

instance formallyUnramified_descendsAlong_fpqc :
    MorphismProperty.DescendsAlong (@FormallyUnramified.{u}) (@Surjective ⊓ @Flat ⊓ @QuasiCompact) :=
  HasRingHomProperty.descendsAlong_flat RingHom.FormallyUnramified.codescendsAlong_faithfullyFlat

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.UnramifiedFlatDescent
