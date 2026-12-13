/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import HodgeConjecture.Lemmas.AlgebraicTopology.Support.DerivedSections
import HodgeConjecture.Lemmas.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusShift

namespace OAI.AlgebraicTopology.Support.DerivedSectionsShift

open _root_.TopCat
open _root_.TopCat.Sheaf

/-!
# 带支撑导出截面的具体构造与相容平移

两个具体的下有界带支撑函子均与任意整数平移
相容地交换。该构造由内射解消给出的导出单位出发，
应用一般定理 `rightDerivedFunctorPlusCommShift` 得到，无须预先给出
平移比较。局部化与锥的比较，以及所给候选对偶化复形
是否属于下有界范畴，仍需分别处理。
-/

noncomputable section

open _root_.CategoryTheory _root_.TopologicalSpace

universe u

namespace TopCat
open _root_.TopCat
namespace Sheaf
open _root_.TopCat
open _root_.TopCat.Sheaf

variable (X : TopCat.{u})

local instance : HasDerivedCategory (Sheaf AddCommGrpCat.{u} X) :=
  HasDerivedCategory.standard (Sheaf AddCommGrpCat.{u} X)

local instance : HasDerivedCategory AddCommGrpCat.{u} :=
  HasDerivedCategory.standard AddCommGrpCat.{u}

/-- 层值带支撑导出截面函子与平移相容地交换。 -/
instance derivedSheafSectionsWithClosedSupport_commShift (Z : Closeds X) :
    (_root_.OAI.AlgebraicTopology.Support.DerivedSectionsOn.TopCat.Sheaf.derivedSheafSectionsWithClosedSupport X Z).CommShift ℤ := by
  dsimp only [_root_.OAI.AlgebraicTopology.Support.DerivedSectionsOn.TopCat.Sheaf.derivedSheafSectionsWithClosedSupport]
  infer_instance

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- 层值导出函子的单位与平移相容。 -/
instance derivedSheafSectionsWithClosedSupportUnit_commShift (Z : Closeds X) :
    NatTrans.CommShift (_root_.OAI.AlgebraicTopology.Support.DerivedSectionsOn.TopCat.Sheaf.derivedSheafSectionsWithClosedSupportUnit X Z) ℤ :=
  _root_.OAI.Algebra.Homology.DerivedFunctorPlusShift.CategoryTheory.Functor.rightDerivedFunctorPlusUnitCommShift (_root_.OAI.AlgebraicTopology.Support.DerivedSectionsOn.TopCat.Sheaf.sheafSectionsWithClosedSupport X Z)

/-- 群值带支撑导出截面函子与平移相容地交换。 -/
instance derivedClosedSupportSections_commShift (Z : Closeds X) :
    (_root_.OAI.AlgebraicTopology.Support.DerivedSectionsOn.TopCat.Sheaf.derivedClosedSupportSections X Z).CommShift ℤ := by
  dsimp only [_root_.OAI.AlgebraicTopology.Support.DerivedSectionsOn.TopCat.Sheaf.derivedClosedSupportSections]
  infer_instance

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- 群值导出函子的单位与平移相容。 -/
instance derivedClosedSupportSectionsUnit_commShift (Z : Closeds X) :
    NatTrans.CommShift (_root_.OAI.AlgebraicTopology.Support.DerivedSectionsOn.TopCat.Sheaf.derivedClosedSupportSectionsUnit X Z) ℤ :=
  _root_.OAI.Algebra.Homology.DerivedFunctorPlusShift.CategoryTheory.Functor.rightDerivedFunctorPlusUnitCommShift (_root_.OAI.AlgebraicTopology.Support.DerivedSectionsOn.TopCat.Sheaf.closedSupportSections X Z)

end Sheaf
end TopCat

end

end OAI.AlgebraicTopology.Support.DerivedSectionsShift
