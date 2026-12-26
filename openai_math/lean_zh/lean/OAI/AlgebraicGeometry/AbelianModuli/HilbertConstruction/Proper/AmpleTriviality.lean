import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.TrivialAmpleAffine
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Proper.ConnectedReducedConstants
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Ample.PowerStability
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 丰沛性与平凡性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Proper.AmpleTriviality

noncomputable section

/-! 域上的带标点固有既约连通概形若有丰沛的挠线丛，就只是一个点。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {K : Type u} [Field K] {X : Scheme.{u}}
variable (p : X ⟶ Spec (.of K)) [UniversallyClosed p] [IsReduced X] [ConnectedSpace X]
variable (x : Spec (.of K) ⟶ X) (hx : x ≫ p = 𝟙 _)

include x hx in
theorem properPointed_trivialAmple_isIso (hL : (Line.Bundles.LineBundle.trivial X).IsAmple) : IsIso p := by
  let : IsAffine X := TrivialAmpleAffine.trivialAmple_isAffine_of_globalFunctions_isField
    (ConnectedReducedConstants.properConnectedReduced_globalSections_isField p) hL
  have h : p ≫ x = 𝟙 X := by
    simpa only [Category.comp_id] using (ConnectedReducedConstants.properConnectedReduced_map_eq_constant p (𝟙 X) x hx).symm
  exact ⟨⟨x, h, hx⟩⟩

include x hx in
theorem properPointed_ample_torsion_isIso (L : Line.Bundles.LineBundle X) (hL : L.IsAmple)
    (n : ℕ) (hn : 0 < n) (e : (L.tensorPower n).sheaf ≅ Line.Bundles.structureModule X) : IsIso p :=
  properPointed_trivialAmple_isIso p x hx ((hL.tensorPower n hn).of_iso e)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Proper.AmpleTriviality
