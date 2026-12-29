import Mathlib.Algebra.Homology.HomologySequence
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 同调消失与正合列 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.VanishingHomologyExactSequences

noncomputable section

/-! 在复形的短正合列中，相邻项的消失迫使余下的上同调群消失。 -/

open _root_.CategoryTheory _root_.CategoryTheory.Limits

universe u v w

theorem shortExact_homology_X3_isZero {C : Type u} [Category.{v} C] [Abelian C]
    {ι : Type w} {c : ComplexShape ι} {S : ShortComplex (HomologicalComplex C c)}
    (hS : S.ShortExact) (i j : ι) (hij : c.Rel i j)
    (h₂ : IsZero (S.X₂.homology i)) (h₁ : IsZero (S.X₁.homology j)) :
    IsZero (S.X₃.homology i) :=
  (hS.homology_exact₃ i j hij).isZero_of_both_isZero h₂ h₁

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.VanishingHomologyExactSequences
