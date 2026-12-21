/-
Copyright (c) 2020 Markus Himmel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Markus Himmel, Kim Morrison
This file has been modified.
-/
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Group.Shrink
import Mathlib.Algebra.Module.Projective
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 范畴中的射影对象 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Module.CategoryProjectives

open _root_.ModuleCat

/-!
# `R`-模范畴有足够多的射影对象。
-/

/- 为 HilbertConstruction 所作的局部适配，采用默认的精化设置。 -/

universe v u w

open _root_.CategoryTheory _root_.Module

variable {R : Type u} [Ring R] (P : ModuleCat.{v} R)

instance ModuleCat.projective_of_categoryTheory_projective [Module.Projective R P] :
    CategoryTheory.Projective P := by
  refine ⟨fun E X epi => ?_⟩
  obtain ⟨f, h⟩ := Module.projective_lifting_property X.hom E.hom
    ((ModuleCat.epi_iff_surjective _).mp epi)
  exact ⟨ofHom f, hom_ext h⟩

instance ModuleCat.projective_of_module_projective [Small.{v} R] [Projective P] :
    Module.Projective R P := by
  refine Module.Projective.of_lifting_property ?_
  intro _ _ _ _ _ _ f g s
  have : Epi (↟f) := (ModuleCat.epi_iff_surjective (↟f)).mpr s
  exact ⟨(Projective.factorThru (↟g) (↟f)).hom,
    ModuleCat.hom_ext_iff.mp <| Projective.factorThru_comp (↟g) (↟f)⟩

/-- 范畴论中的射影对象概念与模论中的显式定义一致。 -/
theorem IsProjective.iff_projective [Small.{v} R] (P : Type v) [AddCommGroup P] [Module R P] :
    Module.Projective R P ↔ Projective (of R P) :=
  ⟨fun _ => CategoryProjectives.ModuleCat.projective_of_categoryTheory_projective (of R P),
    fun _ => CategoryProjectives.ModuleCat.projective_of_module_projective (of R P)⟩

namespace ModuleCat

variable {M : ModuleCat.{v} R}

-- 我们从 `Module.Projective` 转移相应结果。
/-- 有基的模是射影模。 -/
theorem projective_of_free {ι : Type w} (b : Basis ι R M) : Projective M :=
  have : Module.Projective R M := Module.Projective.of_basis b
  projective_of_categoryTheory_projective M

/-- 模范畴有足够多的射影对象，因为每个模都是某个自由
 模的商。 -/
instance enoughProjectives [Small.{v} R] : EnoughProjectives (ModuleCat.{v} R) where
  presentation M :=
    let e : Basis M R (M →₀ Shrink.{v} R) := ⟨Finsupp.mapRange.linearEquiv (Shrink.linearEquiv R R)⟩
    ⟨{p := ModuleCat.of R (M →₀ Shrink.{v} R)
      projective := projective_of_free e
      f := ofHom <| e.constr ℕ _root_.id
      epi := by
        rw [epi_iff_range_eq_top, LinearMap.range_eq_top]
        refine fun m ↦ ⟨Finsupp.single m 1, ?_⟩
        simp [e, Basis.constr_apply] }⟩

end ModuleCat

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Module.CategoryProjectives
