import Mathlib.AlgebraicGeometry.Pullbacks
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 三个谱态射的复合 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.TripleSpectrumComposition

/-! 三个仿射基底态射的复合是复合环同态诱导的谱态射。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

theorem tripleSpectrumComposition {A B C D : CommRingCat.{u}}
    (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D) (k : A ⟶ D) (hk : f ≫ g ≫ h = k) :
    (Spec.map h ≫ Spec.map g) ≫ Spec.map f = Spec.map k := by
  rw [← Spec.map_comp, ← Spec.map_comp, hk]

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.TripleSpectrumComposition
