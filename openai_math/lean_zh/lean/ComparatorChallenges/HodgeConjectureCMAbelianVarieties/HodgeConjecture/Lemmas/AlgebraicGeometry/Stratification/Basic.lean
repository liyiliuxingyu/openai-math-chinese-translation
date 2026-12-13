/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import HodgeConjecture.Definitions.AlgebraicGeometry.Stratification.Basic
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Locus
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme

namespace OAI.AlgebraicGeometry.Stratification.BasicLe

open _root_.AlgebraicGeometry

/-!
# 约化闭子概形的有限光滑分解

以下引理涉及下列模块中的定义
`HodgeConjecture.Definitions.AlgebraicGeometry.Stratification.Basic`。
-/

/-! ### 仅用于证明的构造 -/

noncomputable section
open _root_.CategoryTheory _root_.Topology _root_.TopologicalSpace
section
universe u
variable {X : Scheme.{u}}

@[simp] lemma range_reducedClosedSubschemeι (S : Closeds X) :
    Set.range (_root_.OAI.AlgebraicGeometry.Stratification.Basic.reducedClosedSubschemeι S) = (S : Set X) :=
  Scheme.IdealSheafData.range_subschemeι _

end
end

noncomputable section

open _root_.CategoryTheory _root_.Topology _root_.TopologicalSpace

section

universe u

variable {X : Scheme.{u}}

variable {K : Type u} [Field K]
  (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f]

lemma reducedClosedSingularRemainder_le (S : Closeds X) :
    _root_.OAI.AlgebraicGeometry.Stratification.Basic.reducedClosedSingularRemainder f S ≤ S := by
  rintro _ ⟨x, _, rfl⟩
  exact (range_reducedClosedSubschemeι S).le ⟨x, rfl⟩

lemma reducedClosedSingularRemainder_lt [PerfectField K] (S : Closeds X) (hS : S ≠ ⊥) :
    _root_.OAI.AlgebraicGeometry.Stratification.Basic.reducedClosedSingularRemainder f S < S := by
  refine lt_of_le_of_ne (reducedClosedSingularRemainder_le f S) ?_
  have hne : Nonempty (_root_.OAI.AlgebraicGeometry.Stratification.Basic.reducedClosedSubscheme S) := by
    obtain ⟨x, hx⟩ := Closeds.coe_nonempty.mpr hS
    obtain ⟨y, _⟩ := (range_reducedClosedSubschemeι S).ge hx
    exact ⟨y⟩
  obtain ⟨x, hx⟩ :=
    (_root_.OAI.AlgebraicGeometry.Stratification.Basic.reducedClosedStructureMap f S).dense_smoothLocus_of_perfectField.nonempty
  intro h
  have hmem : _root_.OAI.AlgebraicGeometry.Stratification.Basic.reducedClosedSubschemeι S x ∈ _root_.OAI.AlgebraicGeometry.Stratification.Basic.reducedClosedSingularRemainder f S := by
    rw [h]
    exact (range_reducedClosedSubschemeι S).le ⟨x, rfl⟩
  obtain ⟨y, hy, hxy⟩ := hmem
  exact hy ((_root_.OAI.AlgebraicGeometry.Stratification.Basic.reducedClosedSubschemeι S).isClosedEmbedding.injective hxy ▸ hx)

/-- 在某一步从闭子集中去掉的光滑片段。 -/
def reducedClosedSmoothPiece (S : Closeds X) : Scheme :=
  (_root_.OAI.AlgebraicGeometry.Stratification.Basic.reducedClosedStructureMap f S).smoothLocus

/-- 该片段在原环境概形中局部闭。 -/
def reducedClosedSmoothPieceι (S : Closeds X) : reducedClosedSmoothPiece f S ⟶ X :=
  (_root_.OAI.AlgebraicGeometry.Stratification.Basic.reducedClosedStructureMap f S).smoothLocus.ι ≫ _root_.OAI.AlgebraicGeometry.Stratification.Basic.reducedClosedSubschemeι S

set_option backward.isDefEq.respectTransparency false in
instance reducedClosedSmoothPieceι_isImmersion (S : Closeds X) :
    IsImmersion (reducedClosedSmoothPieceι f S) := by
  change IsImmersion
    ((_root_.OAI.AlgebraicGeometry.Stratification.Basic.reducedClosedStructureMap f S).smoothLocus.ι ≫ _root_.OAI.AlgebraicGeometry.Stratification.Basic.reducedClosedSubschemeι S)
  infer_instance

instance reducedClosedSmoothPiece_smooth (S : Closeds X) :
    Smooth (reducedClosedSmoothPieceι f S ≫ f) := by
  change Smooth ((_root_.OAI.AlgebraicGeometry.Stratification.Basic.reducedClosedStructureMap f S).smoothLocus.ι ≫
    _root_.OAI.AlgebraicGeometry.Stratification.Basic.reducedClosedSubschemeι S ≫ f)
  exact (_root_.OAI.AlgebraicGeometry.Smooth.Locus.Scheme.Hom.smooth_restrict_smoothLocus (_root_.OAI.AlgebraicGeometry.Stratification.Basic.reducedClosedStructureMap f S))

attribute [local instance] _root_.OAI.AlgebraicGeometry.Stratification.Basic.reducedSmoothStratificationWellFoundedRelation

open scoped Classical in
/-- 由显式递归定义的各步剩余非空闭集所成的有限序列。对该列表中的
每一项，相应的光滑分层为 `reducedClosedSmoothPiece f S`。 -/
def reducedSmoothStratification [PerfectField K] [NoetherianSpace X]
    (S : Closeds X) : List (Closeds X) :=
  if S = ⊥ then []
    else S :: reducedSmoothStratification (_root_.OAI.AlgebraicGeometry.Stratification.Basic.reducedClosedSingularRemainder f S)
termination_by S
decreasing_by
  apply reducedClosedSingularRemainder_lt f S
  assumption

end

end

noncomputable section

open _root_.CategoryTheory _root_.Topology _root_.TopologicalSpace

section

universe u

variable {X : Scheme.{u}}

variable {K : Type u} [Field K]
  (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f]

lemma reducedClosedSmoothPiece_range (S : Closeds X) :
    Set.range (reducedClosedSmoothPieceι f S) =
      (S : Set X) \ (_root_.OAI.AlgebraicGeometry.Stratification.Basic.reducedClosedSingularRemainder f S : Set X) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨(range_reducedClosedSubschemeι S).le ⟨y.1, rfl⟩, ?_⟩
    rintro ⟨z, hz, he⟩
    exact hz ((_root_.OAI.AlgebraicGeometry.Stratification.Basic.reducedClosedSubschemeι S).isClosedEmbedding.injective he ▸ y.2)
  · rintro ⟨hx, hnot⟩
    obtain ⟨y, rfl⟩ := (range_reducedClosedSubschemeι S).ge hx
    have hy : y ∈ (_root_.OAI.AlgebraicGeometry.Stratification.Basic.reducedClosedStructureMap f S).smoothLocus := by
      by_contra hn
      exact hnot ⟨y, hn, rfl⟩
    exact ⟨⟨y, hy⟩, rfl⟩

end

end

end OAI.AlgebraicGeometry.Stratification.BasicLe
