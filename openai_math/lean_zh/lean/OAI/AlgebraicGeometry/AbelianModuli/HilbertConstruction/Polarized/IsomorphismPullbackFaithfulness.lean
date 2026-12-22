import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Moduli.BaseChange
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Embedded.IsomorphismUniqueness
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 同构拉回的忠实性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 忠实的概形基变换能区分实际的带满水平结构的极化同构。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {S T : Scheme.{u}} {g N : ℕ} {δ : Fin g → ℕ}
variable {A B : PolarizationData.PolarizedAbelianWithFullLevel g δ N S}

theorem Moduli.Isomorphisms.LevelPreservingIso.pullback_injective (f : T ⟶ S) [(Over.pullback f).Faithful] :
    Function.Injective (fun e : Moduli.Isomorphisms.LevelPreservingIso A B => e.pullback f) := by
  intro e d h
  apply Moduli.Isomorphisms.LevelPreservingIso.ext_abelian e d
  apply (Over.pullback f).map_injective
  exact congrArg (fun z : Moduli.Isomorphisms.LevelPreservingIso (A.pullback f) (B.pullback f) => z.abelian.hom) h

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
