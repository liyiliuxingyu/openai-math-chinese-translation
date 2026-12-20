import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Global.Sections
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 截面映射的取值 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Global.SectionMapValues

noncomputable section

/-! 将截面视为模层态射时，它在每个开集上的作用是乘以该截面在此开集上的限制。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {X : Scheme.{u}}

theorem moduleSectionHomEquiv_symm_app (M : X.Modules) (z : Γ(M, ⊤)) (V : X.Opens) (r : Γ(X, V)) :
    ((Sections.moduleSectionHomEquiv M).symm z).app V r =
      r • M.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op z := rfl

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Global.SectionMapValues
