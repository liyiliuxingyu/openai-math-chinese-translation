import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Geometric.GeometricFamilyGroupOperations
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 群公理的基变换 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.FamilyGroup

noncomputable section

/-! 已有的交换群公理在任意概形基变换及几何族的典范等同下仍成立。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

theorem Operations.FamilyGroupOperations.baseChange_laws {S T : Scheme.{u}} {X : Over S}
    (D : Operations.FamilyGroupOperations X) (f : T ⟶ S) (h : D.Laws) : (D.baseChange f).Laws := by
  apply (D.map_laws_iff (Over.pullback f)).mpr
  exact ⟨congrArg (Over.pullback f).map h.one_mul, congrArg (Over.pullback f).map h.mul_one,
    congrArg (Over.pullback f).map h.mul_assoc, congrArg (Over.pullback f).map h.left_inv,
    congrArg (Over.pullback f).map h.right_inv, congrArg (Over.pullback f).map h.mul_comm⟩

theorem Operations.FamilyGroupOperations.geometricBaseChange_laws {S : Scheme.{u}} {U T : Over S} {A : Over S}
    (D : Operations.FamilyGroupOperations ((Over.pullback T.hom).obj A)) (f : U ⟶ T) (h : D.Laws) :
    (D.geometricBaseChange f).Laws :=
  (D.geometricBaseChange_laws_iff f).mpr (D.baseChange_laws f.left h)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.FamilyGroup
