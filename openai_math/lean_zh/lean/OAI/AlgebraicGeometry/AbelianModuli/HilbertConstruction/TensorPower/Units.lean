import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.TensorPower.Maps
import Mathlib.Algebra.Group.Commute.Units
import Mathlib.CategoryTheory.Endomorphism
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 单位对象 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.TensorPower.Units

noncomputable section

/-! 正次张量幂可判定带平凡化的线丛间映射的可逆性。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped BigOperators

universe u

variable {X : Scheme.{u}}

/-- 结构模的自态射通过乘以它在单位元上的值来作用。 -/
theorem structureModuleEnd_app (a : End (Line.Bundles.structureModule X)) (U : X.Opens) (r : Γ(X, U)) :
    a.app U r = r * (show Γ(X, U) from a.app U (1 : Γ(X, U))) := by
  have ha := a.app_smul r (1 : Γ(X, U))
  change a.app U (r * (1 : Γ(X, U))) = r * (show Γ(X, U) from a.app U (1 : Γ(X, U))) at ha
  exact (congrArg (fun z : Γ(X, U) => a.app U z) (mul_one r)).symm.trans ha

/-- 结构模自态射的复合幂对应于其局部函数的普通幂。 -/
theorem structureModuleEnd_pow_app (a : End (Line.Bundles.structureModule X)) (n : ℕ) (U : X.Opens)
    (r : Γ(X, U)) :
    (a ^ n).app U r = r * (show Γ(X, U) from a.app U (1 : Γ(X, U))) ^ n := by
  induction n with
  | zero =>
    change r = r * (show Γ(X, U) from a.app U (1 : Γ(X, U))) ^ 0
    rw [pow_zero, mul_one]
  | succ n ih =>
    rw [pow_succ']
    change a.app U ((a ^ n).app U r) = _
    exact (structureModuleEnd_app a U _).trans
      ((congrArg (fun z : Γ(X, U) => z * (show Γ(X, U) from a.app U (1 : Γ(X, U)))) ih).trans
        (by rw [pow_succ, mul_assoc]))

/-- 在典范单位比较映射下，标量乘法的张量幂对应于其普通幂。 -/
theorem tensorPowerMap_unit_conjugation (a : End (Line.Bundles.structureModule X)) (n : ℕ) :
    (Maps.tensorPowerUnitIso X n).inv ≫ Maps.tensorPowerMap a n ≫ (Maps.tensorPowerUnitIso X n).hom = a ^ n := by
  apply Scheme.Modules.hom_ext
  intro U
  apply ConcreteCategory.hom_ext
  intro r
  change Γ(X, U) at r
  have he := congrArg (fun β : Tensor.Powers.SheafMultilinearMap (Line.Bundles.structureModule X) n (Line.Bundles.structureModule X) =>
    β.app U (fun _ => a.app U (1 : Γ(X, U)))) (Maps.tensorPowerUnitHom_spec X n)
  change (Maps.tensorPowerUnitHom X n).app U
      ((Maps.tensorPowerMultilinear (Line.Bundles.structureModule X) n).app U
        (fun _ => a.app U (1 : Γ(X, U)))) =
    (show Γ(X, U) from ∏ _ : Fin n, (show Γ(X, U) from a.app U (1 : Γ(X, U)))) at he
  change (Maps.tensorPowerUnitHom X n).app U ((Maps.tensorPowerSection a n).app U r) = (a ^ n).app U r
  rw [Maps.tensorPowerSection_app]
  let c : Γ(X, U) := a.app U (1 : Γ(X, U))
  have hp : (∏ _ : Fin n, c) = c ^ n := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hm := (Maps.tensorPowerUnitHom X n).app_smul r
    ((Maps.tensorPowerMultilinear (Line.Bundles.structureModule X) n).app U (fun _ => c))
  change (Maps.tensorPowerUnitHom X n).app U
      (r • (Maps.tensorPowerMultilinear (Line.Bundles.structureModule X) n).app U (fun _ => c)) =
    r * (show Γ(X, U) from (Maps.tensorPowerUnitHom X n).app U
      ((Maps.tensorPowerMultilinear (Line.Bundles.structureModule X) n).app U (fun _ => c))) at hm
  exact hm.trans ((congrArg (fun z : Γ(X, U) => r * z) (he.trans hp)).trans
    (structureModuleEnd_pow_app a n U r).symm)

/-- 对结构模的自态射，取正次张量幂反映可逆性。 -/
theorem isIso_of_tensorPowerMap_unit (a : End (Line.Bundles.structureModule X)) (n : ℕ) (hn : 0 < n)
    [IsIso (Maps.tensorPowerMap a n)] : IsIso a := by
  have : IsIso (a ^ n) := (tensorPowerMap_unit_conjugation a n) ▸ inferInstance
  exact (isUnit_iff_isIso a).mp
    ((isUnit_pow_iff (Nat.ne_of_gt hn)).mp ((isUnit_iff_isIso (a ^ n)).mpr this))

/-- 若两个层都已选定线丛标架，则正次张量幂可判定映射的可逆性。 -/
theorem isIso_of_tensorPowerMap_of_frames {L M : X.Modules} (a : L ⟶ M) (n : ℕ) (hn : 0 < n)
    (e : L ≅ Line.Bundles.structureModule X) (h : M ≅ Line.Bundles.structureModule X)
    [IsIso (Maps.tensorPowerMap a n)] : IsIso a := by
  let b : End (Line.Bundles.structureModule X) := e.inv ≫ a ≫ h.hom
  have hb : Maps.tensorPowerMap b n = Maps.tensorPowerMap e.inv n ≫ Maps.tensorPowerMap a n ≫ Maps.tensorPowerMap h.hom n := by
    dsimp [b]
    rw [Maps.tensorPowerMap_comp, Maps.tensorPowerMap_comp]
  have : IsIso (Maps.tensorPowerMap e.inv n) := (Maps.tensorPowerFunctor X n).map_isIso e.inv
  have : IsIso (Maps.tensorPowerMap h.hom n) := (Maps.tensorPowerFunctor X n).map_isIso h.hom
  have : IsIso (Maps.tensorPowerMap b n) := hb.symm ▸ inferInstance
  have : IsIso b := isIso_of_tensorPowerMap_unit b n hn
  have hab : a = e.hom ≫ b ≫ h.inv := by simp [b]
  rw [hab]
  infer_instance

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.TensorPower.Units
