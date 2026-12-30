import Mathlib.AlgebraicGeometry.AffineScheme
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 仿射概形与整体截面环的谱的同构 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Affine.IsoSpecSections

noncomputable section

/-! 典范仿射同构在整体截面上诱导原来的谱同构，
无须选择坐标。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

theorem affineIsoSpec_inv_appTop (X : Scheme.{0}) [IsAffine X] :
    X.isoSpec.inv.appTop = (Scheme.ΓSpecIso Γ(X, ⊤)).inv := by
  have h : X.isoSpec.hom.appTop = (Scheme.ΓSpecIso Γ(X, ⊤)).hom :=
    Scheme.toSpecΓ_appTop X
  apply (cancel_epi (Scheme.ΓSpecIso Γ(X, ⊤)).hom).mp
  rw [← h, ← Scheme.Hom.comp_appTop, X.isoSpec.inv_hom_id, Scheme.Hom.id_appTop,
    h, Iso.hom_inv_id]

theorem openInclusionTopSectionIso (X : Scheme.{0}) (U : X.Opens) :
    (IsOpenImmersion.ΓIsoTop U.ι).hom ≫
      X.presheaf.map (eqToHom U.opensRange_ι.symm).op = U.topIso.hom := by
  have h : (IsOpenImmersion.ΓIsoTop U.ι).inv =
      U.ι.appLE U.ι.opensRange ⊤ (by rw [U.ι.preimage_opensRange]) := by
    simp only [IsOpenImmersion.ΓIsoTop, Iso.trans_inv, Functor.mapIso_inv, Iso.op_inv,
      eqToIso.inv, Iso.symm_inv, Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE]
  apply (cancel_epi (IsOpenImmersion.ΓIsoTop U.ι).inv).mp
  rw [Iso.inv_hom_id_assoc, h, Scheme.Opens.ι_appLE, Scheme.Opens.topIso_hom]
  exact (congrArg X.presheaf.map (Subsingleton.elim _ _)).trans (X.presheaf.map_comp _ _)

end

end OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Affine.IsoSpecSections
