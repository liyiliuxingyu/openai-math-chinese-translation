import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LineBundle.EndBaseChange
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 自同态的转移 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 线丛自同态的标量在线丛同构下保持不变。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {X : Scheme.{u}}

theorem Line.Bundles.LineBundle.endScalar_transport (L M : Line.Bundles.LineBundle X) (e : L.sheaf ≅ M.sheaf) (φ : End L.sheaf) :
    M.endScalar (e.inv ≫ φ ≫ e.hom) = L.endScalar φ := by
  have h : e.inv ≫ φ ≫ e.hom = Global.ModuleScalars.globalModuleScalar M.sheaf (L.endScalar φ) := by
    have hφ := Line.Bundles.LineBundle.globalModuleScalar_endScalar L φ
    rw [← hφ, ← Category.assoc, ← Global.ModuleScalars.globalModuleScalar_natural, Category.assoc,
      e.inv_hom_id, Category.comp_id, L.endScalar_globalModuleScalar]
  exact (congrArg M.endScalar h).trans (M.endScalar_globalModuleScalar _)

theorem Line.Bundles.LineBundle.endScalar_transport_eq (L M : Line.Bundles.LineBundle X) (e : L.sheaf ≅ M.sheaf)
    (φ : End L.sheaf) (ψ : End M.sheaf) (h : φ ≫ e.hom = e.hom ≫ ψ) :
    L.endScalar φ = M.endScalar ψ := by
  have h' : e.inv ≫ φ ≫ e.hom = ψ :=
    (congrArg (fun k => e.inv ≫ k) h).trans (e.inv_hom_id_assoc ψ)
  exact (Line.Bundles.LineBundle.endScalar_transport L M e φ).symm.trans (congrArg M.endScalar h')

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
