import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Global.Sections
import Mathlib.Algebra.Category.Grp.Zero
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 空集上的模截面 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.EmptyModuleSections

noncomputable section

/-! 模层在空开集上的截面集是单点集。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

theorem moduleSections_subsingleton_of_empty {X : Scheme.{u}} (M : X.Modules)
    {U : X.Opens} (hU : U = ⊥) : Subsingleton Γ(M, U) := by
  let F : TopCat.Sheaf AddCommGrpCat X := ⟨M.presheaf, M.isSheaf⟩
  exact AddCommGrpCat.subsingleton_of_isZero (F.isTerminalOfEqEmpty hU).isZero

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.EmptyModuleSections
