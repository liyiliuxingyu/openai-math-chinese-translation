/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import HodgeConjecture.Definitions.AlgebraicTopology.Support.SectionRestrictionCone

namespace OAI.AlgebraicTopology.Support.SectionRestrictionIs

open _root_.TopCat
open _root_.TopCat.Sheaf

/-!
# 定义带支撑截面的核与开集间限制映射的锥

关于下述模块中各项定义的引理
`HodgeConjecture.Definitions.AlgebraicTopology.Support.SectionRestrictionCone`。
-/

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.TopologicalSpace Opposite

universe u

namespace TopCat
open _root_.TopCat
namespace Sheaf
open _root_.TopCat
open _root_.TopCat.Sheaf

variable (X : TopCat.{u})

variable (U V : Opens X) (K : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℤ)

/-- 在被排除的开集所含的任一开集上，带支撑截面群均为零，
因为用来定义该群的限制映射是同构。 -/
theorem supportedOutsideSections_isZero_of_le (F : Sheaf AddCommGrpCat.{u} X)
    (hVU : V ≤ U) :
    IsZero (((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutside X U).obj F).obj.obj (op V)) := by
  have he : U.isOpenEmbedding.functor.obj ((Opens.map U.inclusion').obj V) = V := by
    rw [Opens.functor_map_eq_inf, inf_eq_left.mpr hVU]
  have hi : IsIso (U.isOpenEmbedding.isOpenMap.adjunction.counit.app V) := by
    rw [show U.isOpenEmbedding.isOpenMap.adjunction.counit.app V = eqToHom he from
      Subsingleton.elim _ _]
    infer_instance
  let r := ((_root_.OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.toOpenRestrictionPushforward X U).app F).hom.app (op V)
  have : IsIso r := by
    change IsIso (F.obj.map (U.isOpenEmbedding.isOpenMap.adjunction.counit.app V).op)
    infer_instance
  exact (isZero_kernel_of_mono r).of_iso (_root_.OAI.AlgebraicTopology.Support.DerivedSectionsOn.TopCat.Sheaf.sheafSectionsSupportedOutsideOnOpenIso X U V F)

end Sheaf
end TopCat

end

end OAI.AlgebraicTopology.Support.SectionRestrictionIs
