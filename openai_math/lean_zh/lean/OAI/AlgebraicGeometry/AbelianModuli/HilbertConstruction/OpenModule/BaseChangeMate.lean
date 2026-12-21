import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.CategoryTheory.Adjunction.Mates
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 基变换的伴随对应态射 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.OpenModule.BaseChangeMate.OpenPullbackSquare

noncomputable section

/-! 对到开子概形的限制，基变换的典范伴随对应态射可逆。 -/
open _root_.CategoryTheory _root_.CategoryTheory.Functor _root_.AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens)

/-- 沿两个相等的复合概形态射所取的直像一致。 -/
def pushforwardSquareIso :
    Scheme.Modules.pushforward (f ⁻¹ᵁ U).ι ⋙ Scheme.Modules.pushforward f ≅
      Scheme.Modules.pushforward (f ∣_ U) ⋙ Scheme.Modules.pushforward U.ι :=
  Scheme.Modules.pushforwardComp (f ⁻¹ᵁ U).ι f ≪≫
    Scheme.Modules.pushforwardCongr (morphismRestrict_ι f U).symm ≪≫
    (Scheme.Modules.pushforwardComp (f ∣_ U) U.ι).symm

/-- 基变换映射是经开限制伴随得到的对应态射。 -/
def openBaseChangeMap :
    Scheme.Modules.pushforward f ⋙ Scheme.Modules.restrictFunctor U.ι ⟶
      Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι ⋙ Scheme.Modules.pushforward (f ∣_ U) :=
  ((mateEquiv (Scheme.Modules.restrictAdjunction (f ⁻¹ᵁ U).ι)
    (Scheme.Modules.restrictAdjunction U.ι)).symm
      (TwoSquare.mk _ _ _ _ (pushforwardSquareIso f U).hom)).natTrans

/-- 利用原像开集上的单位和基底开集上的余单位，
可以算出该伴随对应态射。 -/
theorem openBaseChangeMap_app (M : X.Modules) :
    (openBaseChangeMap f U).app M =
      (Scheme.Modules.restrictFunctor U.ι).map
        ((Scheme.Modules.pushforward f).map
          ((Scheme.Modules.restrictAdjunction (f ⁻¹ᵁ U).ι).unit.app M)) ≫
      (Scheme.Modules.restrictFunctor U.ι).map
        ((pushforwardSquareIso f U).hom.app
          ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).obj M)) ≫
      (Scheme.Modules.restrictAdjunction U.ι).counit.app
        ((Scheme.Modules.pushforward (f ∣_ U)).obj
          ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).obj M)) := by
  dsimp [openBaseChangeMap, mateEquiv]
  simp only [Category.id_comp, Category.comp_id]
  erw [(Scheme.Modules.restrictFunctor U.ι).map_id,
    (Scheme.Modules.restrictFunctor U.ι).map_id, Category.id_comp, Category.id_comp]

/-- 限制不改变像开集上的底层映射。 -/
theorem restrict_map_app {Z W : Scheme.{u}} (i : Z ⟶ W) [IsOpenImmersion i]
    {M N : W.Modules} (a : M ⟶ N) (V : Z.Opens) :
    ((Scheme.Modules.restrictFunctor i).map a).app V = a.app (i ''ᵁ V) := rfl

/-- 在基底开集上，其原像开集所对应的单位在直像上
为同构。 -/
theorem restrictedUnit_isIso (M : X.Modules) :
    IsIso ((Scheme.Modules.restrictFunctor U.ι).map
      ((Scheme.Modules.pushforward f).map
        ((Scheme.Modules.restrictAdjunction (f ⁻¹ᵁ U).ι).unit.app M))) := by
  apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
  intro W
  rw [restrict_map_app, Scheme.Modules.pushforward_map_app,
    Scheme.Modules.restrictAdjunction_unit_app_app]
  let V := f ⁻¹ᵁ U
  let O := f ⁻¹ᵁ (U.ι ''ᵁ W)
  have hle : O ≤ V := f.preimage_mono (U.ι_image_le W)
  have he : V.ι ''ᵁ (V.ι ⁻¹ᵁ O) = O := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
      inf_eq_right.mpr hle]
  have hi : IsIso (homOfLE (V.ι.image_preimage_le O)) := by
    rw [show homOfLE (V.ι.image_preimage_le O) = eqToHom he from Subsingleton.elim _ _]
    infer_instance
  exact Functor.map_isIso M.presheaf (homOfLE (V.ι.image_preimage_le O)).op

/-- 典范的开基变换映射可逆。 -/
theorem openBaseChangeMap_isIso : IsIso (openBaseChangeMap f U) := by
  have (M : X.Modules) : IsIso ((openBaseChangeMap f U).app M) := by
    rw [openBaseChangeMap_app]
    have := restrictedUnit_isIso f U M
    infer_instance
  exact NatIso.isIso_of_isIso_app _

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.OpenModule.BaseChangeMate.OpenPullbackSquare
