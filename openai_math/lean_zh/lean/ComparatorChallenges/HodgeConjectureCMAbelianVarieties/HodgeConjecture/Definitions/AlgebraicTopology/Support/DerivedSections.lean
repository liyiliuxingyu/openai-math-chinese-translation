/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.Functors
import Mathlib.Topology.Sets.Closeds

namespace OAI.AlgebraicTopology.Support.DerivedSections

open _root_.TopCat
open _root_.TopCat.Sheaf

/-!
# 带支撑的层截面的具体构造及其右导出函子

对于 `X` 的开子集 `U`，限制给出自然映射 `F → j_* (F|_U)`。
其核是支撑包含于 `U` 的闭补集的截面所成的层。
本文件利用 Mathlib 的内射解消工具，构造这一加性函子
及其在下有界导出范畴上的右导出函子。

这里同时构造了通常记作 `RΓ_Z` 的层值局部上同调运算
与阿贝尔群值的导出整体截面 `RΓ_Z`，并明确列出
二者各自不同的源范畴和目标范畴。

将 Borel--Moore 同调与带支撑上同调等同、同本项目中限制映射的映射锥模型比较，
以及与平移相容地交换，
分别由独立的定理给出。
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

/-- 设 `X` 为拓扑空间，`U ⊆ X` 为开子集，`j : U → X` 为包含映射。
此函子将阿贝尔群层 `F` 送至 `j_*(F|_U)`，后者在开集 `V ⊆ X` 上的截面
即为 `F(V ∩ U)` 中的截面。 -/
def openRestrictionPushforward (U : Opens X) :
    Sheaf AddCommGrpCat.{u} X ⥤ Sheaf AddCommGrpCat.{u} X :=
  U.isOpenEmbedding.sheafPullback AddCommGrpCat ⋙
    pushforward AddCommGrpCat U.inclusion'

/-- 设 `X` 为拓扑空间，`U ⊆ X` 为开集。此自然变换在阿贝尔群层
`F` 处的分量为限制态射 `F → j_*(F|_U)`，其中 `j : U → X` 为包含映射。
在每个开集 `V` 上，这就是限制映射 `F(V) → F(V ∩ U)`。 -/
def toOpenRestrictionPushforward (U : Opens X) :
    𝟭 (Sheaf AddCommGrpCat.{u} X) ⟶ openRestrictionPushforward X U where
  app F := ⟨{
    app V := F.obj.map (U.isOpenEmbedding.isOpenMap.adjunction.counit.app V.unop).op
    naturality V W f := by
      change F.obj.map f ≫ F.obj.map _ = F.obj.map _ ≫ F.obj.map _
      rw [← F.obj.map_comp, ← F.obj.map_comp]
      congr 1 }⟩
  naturality F G f := by
    apply CategoryTheory.Sheaf.hom_ext_iff.mpr
    ext V : 2
    exact (f.hom.naturality _).symm

/-- 设 `X` 为拓扑空间，`U` 和 `V` 为开子集，`F` 为 `X` 上的阿贝尔群层。
这里给出同构 `(j_*(F|_U))(V) ≅ F(V ∩ U)`，其中 `j : U → X` 为包含映射。 -/
def supportedOutsideIntersectionIso (U V : Opens X) (F : Sheaf AddCommGrpCat.{u} X) :
    ((openRestrictionPushforward X U).obj F).presheaf.obj (op V) ≅ F.presheaf.obj (op (V ⊓ U)) :=
  F.obj.mapIso (eqToIso (congrArg op (Opens.functor_map_eq_inf U V)))

/-- 设 `X` 为拓扑空间，`U ⊆ X` 为开集。函子 `Γ_{X \ U}` 将阿贝尔群层
`F` 送至限制态射 `F → j_*(F|_U)` 的核，其中 `j : U → X` 为包含映射。
该核在开集 `V` 上的截面是 `F(V)` 中在 `V ∩ U` 上为零的截面，
等价地，也就是支撑包含于闭集 `X \ U` 的截面。 -/
def sheafSectionsSupportedOutside (U : Opens X) :
    -- `F ↦ Γ_{X \ U}(F)` 给出由在 `U` 上为零的截面构成的子层。
    Sheaf AddCommGrpCat.{u} X ⥤ Sheaf AddCommGrpCat.{u} X where
  obj F := kernel ((toOpenRestrictionPushforward X U).app F)
  map f := kernel.map _ _ f ((openRestrictionPushforward X U).map f)
    ((toOpenRestrictionPushforward X U).naturality f).symm
  map_id F := by
    apply (cancel_mono (kernel.ι _)).1
    simp
  map_comp f g := by
    apply (cancel_mono (kernel.ι _)).1
    simp

set_option backward.isDefEq.respectTransparency false in
instance (U : Opens X) : (sheafSectionsSupportedOutside X U).Additive where
  map_add {F G} f g := by
    apply (cancel_mono (kernel.ι _)).1
    simp [sheafSectionsSupportedOutside, Preadditive.add_comp, Preadditive.comp_add]

/-- 设 `X` 为拓扑空间，`U ⊆ X` 为开集，`F` 为阿贝尔群层。自然态射
`Γ_{X \ U}(F) → F` 将在 `U` 上为零的截面嵌入 `F` 的全体截面中。 -/
def sheafSectionsSupportedOutsideInclusion (U : Opens X) :
    sheafSectionsSupportedOutside X U ⟶ 𝟭 (Sheaf AddCommGrpCat.{u} X) where
  app F := kernel.ι ((toOpenRestrictionPushforward X U).app F)
  naturality F G f := by simp [sheafSectionsSupportedOutside]

/-- 限制到空开子空间后再取直像，得到零层。 -/
lemma isZero_openRestrictionPushforward_bot (F : Sheaf AddCommGrpCat.{u} X) :
    IsZero ((openRestrictionPushforward X ⊥).obj F) :=
  (pushforward AddCommGrpCat (⊥ : Opens X).inclusion').map_isZero
    ((isZero_iff_stalkFunctor_obj_isZero _).2 fun x => False.elim x.property)

instance (F : Sheaf AddCommGrpCat.{u} X) :
    IsIso ((sheafSectionsSupportedOutsideInclusion X ⊥).app F) := by
  change IsIso (kernel.ι ((toOpenRestrictionPushforward X ⊥).app F))
  rw [(isZero_openRestrictionPushforward_bot X F).eq_zero_of_tgt
    ((toOpenRestrictionPushforward X ⊥).app F)]
  infer_instance

local instance supportSheafHasDerivedCategory :
    HasDerivedCategory (Sheaf AddCommGrpCat.{u} X) :=
  HasDerivedCategory.standard (Sheaf AddCommGrpCat.{u} X)

local instance supportGroupsHasDerivedCategory : HasDerivedCategory AddCommGrpCat.{u} :=
  HasDerivedCategory.standard AddCommGrpCat.{u}

end Sheaf
end TopCat

end

end OAI.AlgebraicTopology.Support.DerivedSections
