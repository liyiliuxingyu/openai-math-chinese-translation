/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
This file has been modified.
-/
import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech
import Mathlib.AlgebraicGeometry.Modules.Sheaf
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 截面的 Čech 指标 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Ordered.SectionCechIndices

noncomputable section

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Category _root_.CategoryTheory.Limits _root_.CategoryTheory.Preadditive Opposite _root_.TopologicalSpace

universe u

/-- 在 `n` 次上为有序 Čech 复形提供指标的严格递增元组。 -/
def OrderedCechIndex (ι : Type u) [Preorder ι] (n : ℕ) :=
  {i : Fin (n + 1) → ι // StrictMono i}

/-- 从严格递增元组中删去一项后，所得元组仍严格递增。 -/
def OrderedCechIndex.delete {ι : Type u} [Preorder ι] {n : ℕ}
    (i : OrderedCechIndex ι (n + 1)) (k : Fin (n + 2)) :
    OrderedCechIndex ι n :=
  ⟨i.1 ∘ (SimplexCategory.δ k).toOrderHom,
    i.2.comp ((SimplexCategory.δ k).toOrderHom.monotone.strictMono_of_injective
      (by
        simpa [SimplexCategory.δ] using
          (Fin.succAboveOrderEmb k).injective))⟩

@[simp]
theorem OrderedCechIndex.delete_delete {ι : Type u} [Preorder ι] {n : ℕ}
    (k : OrderedCechIndex ι (n + 1 + 1)) {i j : Fin (n + 2)} (hij : i ≤ j) :
    (k.delete j.succ).delete i = (k.delete i.castSucc).delete j := by
  apply Subtype.ext
  funext a
  have hδ := ConcreteCategory.congr_hom
    (SimplexCategory.δ_comp_δ hij)
  exact congrArg k.1 (hδ a)

/-- 次数不小于有限覆盖的大小时，不存在有序 Čech 指标。 -/
theorem isEmpty_orderedCechIndex_of_card_le
    (ι : Type u) [Fintype ι] [Preorder ι] (n : ℕ) (h : Fintype.card ι ≤ n) :
    IsEmpty (OrderedCechIndex ι n) := by
  constructor
  intro i
  have hi : n + 1 ≤ Fintype.card ι := by
    simpa using Fintype.card_le_of_injective i.1 i.2.injective
  omega

/-- 以严格递增元组为指标的各交集的形式余积。 -/
noncomputable def orderedCechFormalObject {X : Scheme.{u}}
    {ι : Type u} [LinearOrder ι] (U : ι → X.Opens) (n : ℕ) :
    FormalCoproduct X.Opens where
  I := OrderedCechIndex ι n
  obj i := ∏ᶜ fun k : Fin (n + 1) => U (i.1 k)

/-- 删去一项在有序的交集族之间诱导出面映射。 -/
noncomputable def orderedCechFace {X : Scheme.{u}}
    {ι : Type u} [LinearOrder ι] (U : ι → X.Opens)
    (n : ℕ) (k : Fin (n + 2)) :
    orderedCechFormalObject U (n + 1) ⟶ orderedCechFormalObject U n where
  f i := i.delete k
  φ i := (((FormalCoproduct.mk _ U).mapPower
    (SimplexCategory.δ k).toOrderHom.toFun).φ i.1)

theorem orderedCechFace_comp {X : Scheme.{u}}
    {ι : Type u} [LinearOrder ι] (U : ι → X.Opens) (n : ℕ)
    {i j : Fin (n + 2)} (hij : i ≤ j) :
    orderedCechFace U (n + 1) j.succ ≫ orderedCechFace U n i =
      orderedCechFace U (n + 1) i.castSucc ≫ orderedCechFace U n j := by
  let V : FormalCoproduct X.Opens := FormalCoproduct.mk _ U
  have hmap :
      V.mapPower (SimplexCategory.δ j.succ).toOrderHom.toFun ≫
          V.mapPower (SimplexCategory.δ i).toOrderHom.toFun =
        V.mapPower (SimplexCategory.δ i.castSucc).toOrderHom.toFun ≫
          V.mapPower (SimplexCategory.δ j).toOrderHom.toFun := by
    rw [← FormalCoproduct.mapPower_comp,
      ← FormalCoproduct.mapPower_comp]
    congr 1
    exact funext (ConcreteCategory.congr_hom
      (SimplexCategory.δ_comp_δ hij))
  let hf :
      (orderedCechFace U (n + 1) j.succ ≫ orderedCechFace U n i).f =
        (orderedCechFace U (n + 1) i.castSucc ≫ orderedCechFace U n j).f :=
    funext fun k => OrderedCechIndex.delete_delete k hij
  apply FormalCoproduct.hom_ext hf
  intro k
  have hk := ((FormalCoproduct.hom_ext_iff _ _).1 hmap).2 k.1
  change
    ((V.mapPower (SimplexCategory.δ j.succ).toOrderHom.toFun ≫
          V.mapPower (SimplexCategory.δ i).toOrderHom.toFun).φ k.1 ≫
        eqToHom _) =
      (V.mapPower (SimplexCategory.δ i.castSucc).toOrderHom.toFun ≫
        V.mapPower (SimplexCategory.δ j).toOrderHom.toFun).φ k.1
  simpa only using hk

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Ordered.SectionCechIndices
