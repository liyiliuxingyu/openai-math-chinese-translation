import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.TensorPower.Maps
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Section.Gluing
import Mathlib.LinearAlgebra.Multilinear.Curry
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 张量幂的乘法 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-!
将乘以一个固定截面的运算实现为相邻两次张量幂层之间的实际态射。
在协调各个局部构造的延拓时，这给出了随次数增大而得到的
整体过渡映射。
-/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {X : Scheme.{u}} {L M : X.Modules} {n : ℕ}

/-- 将一个截面的值代入层的多重线性映射的第一个变元。 -/
def Tensor.Powers.SheafMultilinearMap.insertSection (β : Tensor.Powers.SheafMultilinearMap L (n + 1) M)
    (s : Line.Bundles.structureModule X ⟶ L) : Tensor.Powers.SheafMultilinearMap L n M where
  app U := (β.app U).curryLeft (s.app U (1 : Γ(X, U)))
  naturality {U V} h v := by
    have hs : L.presheaf.map h.op (s.app U (1 : Γ(X, U))) = s.app V (1 : Γ(X, V)) :=
      (L.unitHomEquiv s).property h.op
    have hc : (fun i : Fin (n + 1) =>
        L.presheaf.map h.op
          (Fin.cons (α := fun _ : Fin (n + 1) => Γ(L, U)) (s.app U (1 : Γ(X, U))) v i)) =
        Fin.cons (α := fun _ : Fin (n + 1) => Γ(L, V))
          (s.app V (1 : Γ(X, V))) (fun i => L.presheaf.map h.op (v i)) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hs
      · rfl
    exact (β.naturality h (Fin.cons (s.app U (1 : Γ(X, U))) v)).trans
      (congrArg (β.app V) hc)

/-- 将第 n 次张量幂的截面乘以线丛的一个固定截面。 -/
def Section.PowerMultiplication.multiplyPowerBySection (s : Line.Bundles.structureModule X ⟶ L) (n : ℕ) :
    TensorPower.PowerSheaf.tensorPowerModule L n ⟶ TensorPower.PowerSheaf.tensorPowerModule L (n + 1) :=
  (TensorPower.PowerSheaf.tensorPowerHomEquiv L (TensorPower.PowerSheaf.tensorPowerModule L (n + 1)) n).symm
    ((TensorPower.Maps.tensorPowerMultilinear L (n + 1)).insertSection s)

theorem Section.PowerMultiplication.multiplyPowerBySection_spec (s : Line.Bundles.structureModule X ⟶ L) (n : ℕ) :
    (TensorPower.Maps.tensorPowerMultilinear L n).postcomp (Section.PowerMultiplication.multiplyPowerBySection s n) =
      (TensorPower.Maps.tensorPowerMultilinear L (n + 1)).insertSection s :=
  (TensorPower.Maps.tensorPowerMultilinear_postcomp _).trans
    ((TensorPower.PowerSheaf.tensorPowerHomEquiv L (TensorPower.PowerSheaf.tensorPowerModule L (n + 1)) n).apply_symm_apply _)

/-- 截面的第 n 次幂乘以该截面得到它的下一次幂。 -/
theorem Section.PowerMultiplication.tensorPowerSection_multiply (s : Line.Bundles.structureModule X ⟶ L) (n : ℕ) :
    TensorPower.Maps.tensorPowerSection s n ≫ Section.PowerMultiplication.multiplyPowerBySection s n = TensorPower.Maps.tensorPowerSection s (n + 1) := by
  apply Scheme.Modules.hom_ext
  intro U
  apply ConcreteCategory.hom_ext
  intro r
  change Γ(X, U) at r
  change (Section.PowerMultiplication.multiplyPowerBySection s n).app U ((TensorPower.Maps.tensorPowerSection s n).app U r) =
    (TensorPower.Maps.tensorPowerSection s (n + 1)).app U r
  rw [TensorPower.Maps.tensorPowerSection_app, TensorPower.Maps.tensorPowerSection_app]
  have he := congrArg (fun β : Tensor.Powers.SheafMultilinearMap L n (TensorPower.PowerSheaf.tensorPowerModule L (n + 1)) =>
    β.app U (fun _ => s.app U (1 : Γ(X, U)))) (Section.PowerMultiplication.multiplyPowerBySection_spec s n)
  have hc : Fin.cons (s.app U (1 : Γ(X, U))) (fun _ : Fin n => s.app U (1 : Γ(X, U))) =
      (fun _ : Fin (n + 1) => s.app U (1 : Γ(X, U))) := by
    funext i
    refine Fin.cases rfl (fun _ => rfl) i
  change (Section.PowerMultiplication.multiplyPowerBySection s n).app U
      ((TensorPower.Maps.tensorPowerMultilinear L n).app U (fun _ => s.app U (1 : Γ(X, U)))) =
    (TensorPower.Maps.tensorPowerMultilinear L (n + 1)).app U
      (Fin.cons (s.app U (1 : Γ(X, U))) (fun _ => s.app U (1 : Γ(X, U)))) at he
  exact ((Section.PowerMultiplication.multiplyPowerBySection s n).app_smul r _).trans
    (congrArg (fun z : Γ(TensorPower.PowerSheaf.tensorPowerModule L (n + 1), U) => r • z)
      (he.trans (congrArg ((TensorPower.Maps.tensorPowerMultilinear L (n + 1)).app U) hc)))

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
