import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 标号枚举 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 有序满水平标号的一种固定枚举。 -/

variable {g n : ℕ} [NeZero n]

def PolarizationData.PolarizedAbelianWithFullLevel.fullLevelLabelEnumeration : Fin (n ^ (2 * g)) ≃ Multiplicative (Fin (2 * g) → ZMod n) :=
  ((Fintype.equivFin (Multiplicative (Fin (2 * g) → ZMod n))).trans (finCongr (by simp))).symm

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
