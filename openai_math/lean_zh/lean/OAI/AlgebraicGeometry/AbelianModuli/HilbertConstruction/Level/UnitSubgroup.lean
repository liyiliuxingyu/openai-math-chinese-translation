import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.EndomorphismUnits
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Level.PointGroups
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Level.TorsionDetection
import Mathlib.GroupTheory.Index
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 单位子群 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 在域上，对满水平结构的挠子群作恒等作用的自同构所成的子群具有有限指数。这里未断言该子群无挠。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped _root_.CategoryTheory.MonObj _root_.CategoryTheory.Obj

universe u

variable {S : Scheme.{u}} {g : ℕ} (A : Abelian.Schemes.AbelianScheme g S)

def Abelian.Schemes.AbelianScheme.torsionUnitAction (n : ℕ) (T : Over S) :
    A.EndRingˣ →* (AddMonoid.End (Additive (A.torsionPoints n T)))ˣ :=
  Units.map (A.endRingTorsionAction n T).toMonoidHom

def Abelian.Schemes.AbelianScheme.levelUnitSubgroup (n : ℕ) : Subgroup A.EndRingˣ :=
  (A.torsionUnitAction n (Over.mk (𝟙 S))).ker

theorem Abelian.Schemes.AbelianScheme.mem_levelUnitSubgroup_iff (n : ℕ) (v : A.EndRingˣ) :
    v ∈ A.levelUnitSubgroup n ↔ A.endRingTorsionAction n (Over.mk (𝟙 S)) v.val = 1 := by
  change A.torsionUnitAction n (Over.mk (𝟙 S)) v = 1 ↔ _
  exact Units.ext_iff

theorem Abelian.Schemes.AbelianScheme.levelUnitSubgroup_torsionMap {n : ℕ} (level : A.FullLevel n)
    (v : A.levelUnitSubgroup n) :
    Abelian.Schemes.AbelianScheme.torsionMap n v.val.val.toMul.hom.hom = 𝟙 (A.torsionScheme n) :=
  A.torsionMap_eq_id_of_baseAction level v.val.val
    ((A.mem_levelUnitSubgroup_iff n v.val).mp v.property)

theorem Abelian.Schemes.AbelianScheme.levelUnitSubgroup_finiteIndex {K : Type u} [Field K]
    (B : Abelian.Schemes.AbelianScheme g (Spec (.of K))) {n : ℕ} [NeZero n] (level : B.FullLevel n) :
    (B.levelUnitSubgroup n).FiniteIndex := by
  have := B.fullLevelTorsionEnd_finite level
  exact Subgroup.finiteIndex_ker (B.torsionUnitAction n (Over.mk (𝟙 (Spec (.of K)))))

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
