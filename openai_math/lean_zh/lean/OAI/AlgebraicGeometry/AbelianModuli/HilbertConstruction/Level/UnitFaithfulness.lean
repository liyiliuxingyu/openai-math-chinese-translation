import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Level.PreservingUnits
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Embedded.IsomorphismUniqueness
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 单位的忠实性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 保持水平结构的极化自同构所对应的单位确定整个同构。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {S : Scheme.{u}} {g N : ℕ} {δ : Fin g → ℕ}
variable {A : PolarizationData.PolarizedAbelianWithFullLevel g δ N S}

theorem Moduli.Isomorphisms.LevelPreservingIso.levelUnit_injective : Function.Injective (Moduli.Isomorphisms.LevelPreservingIso.levelUnit (A := A)) := by
  intro e f h
  apply Moduli.Isomorphisms.LevelPreservingIso.ext_abelian
  exact congrArg (fun v : A.abelian.levelUnitSubgroup N => v.val.val.toMul.hom.hom) h

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
