/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import HodgeConjecture.Lemmas.Topology.Dimension.ClosedSubset
import HodgeConjecture.Lemmas.AlgebraicGeometry.Stratification.Basic
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.NormalGeometry
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional

import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.SmoothCoordinates
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.Dimension
import HodgeConjecture.Mathlib.CategoryTheory.ConcreteCategory.Notation

namespace OAI.AlgebraicGeometry.Smooth.SingularLocusDimension

open _root_.AlgebraicGeometry

/-!
# 奇异点集的代数维数更小

在完美域上，约化不可约概形的光滑点集的补集是一个
真闭子集。本文件证明该约化闭子概形的 Krull 维数的严格上界，
包括循环分支情形下的严格上界 `d - p`。这里的界始终
针对代数维数。
-/

/-! ### 仅用于证明的构造 -/

noncomputable section

open _root_.CategoryTheory _root_.Topology _root_.TopologicalSpace

section

universe u

variable {K : Type u} [Field K] {X : Scheme.{u}}
  (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f]

/-- 赋予约化闭子概形结构的奇异点集。 -/
def reducedSingularLocus : Scheme := _root_.OAI.AlgebraicGeometry.Stratification.Basic.reducedClosedSubscheme (_root_.OAI.AlgebraicGeometry.Stratification.Basic.singularLocusClosed f)

/-- 它到原概形的典范闭浸入。 -/
def reducedSingularLocusι : reducedSingularLocus f ⟶ X :=
  _root_.OAI.AlgebraicGeometry.Stratification.Basic.reducedClosedSubschemeι (_root_.OAI.AlgebraicGeometry.Stratification.Basic.singularLocusClosed f)

instance reducedSingularLocus_isReduced : IsReduced (reducedSingularLocus f) :=
  inferInstanceAs (IsReduced (_root_.OAI.AlgebraicGeometry.Stratification.Basic.reducedClosedSubscheme (_root_.OAI.AlgebraicGeometry.Stratification.Basic.singularLocusClosed f)))

instance reducedSingularLocusι_isClosedImmersion :
    IsClosedImmersion (reducedSingularLocusι f) :=
  inferInstanceAs (IsClosedImmersion (_root_.OAI.AlgebraicGeometry.Stratification.Basic.reducedClosedSubschemeι (_root_.OAI.AlgebraicGeometry.Stratification.Basic.singularLocusClosed f)))

variable (Y : Over (Spec ↧ℂ))
  [IsIntegral Y.left] [Smooth Y.hom] [_root_.OAI.AlgebraicGeometry.Foundations.ProjectiveSpaceIs.IsProjective Y.hom]

/-- 设 `X` 为 `ℂ` 上的光滑整射影概形，`Z` 为
概形点 `x ∈ X` 的约化闭包。从 `Z` 的奇异点集出发，反复取所得约化
闭子概形的奇异点集，得到递降的闭子集 `S_k`。这个有限
列表依次记录这些闭子集，直至得到空集。相邻两项之差
配备诱导的约化结构后，在 `ℂ` 上是光滑的。 -/
def cycleComponentSingularStratification (x : Y.left) :
    List (Closeds (_root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponent Y.left x)) :=
  letI := _root_.OAI.AlgebraicGeometry.Cycle.SupportEq.cycleComponent_isNoetherian Y x
  _root_.OAI.AlgebraicGeometry.Stratification.BasicLe.reducedSmoothStratification (_root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponentι Y.left x ≫ Y.hom)
    (_root_.OAI.AlgebraicGeometry.Stratification.Basic.singularLocusClosed (_root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponentι Y.left x ≫ Y.hom))

end

end

noncomputable section

open _root_.CategoryTheory _root_.Topology _root_.TopologicalSpace

section

universe u

variable {K : Type u} [Field K] {X : Scheme.{u}}
  (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f]

@[simp] theorem range_reducedSingularLocusι :
    Set.range (reducedSingularLocusι f) = (f.smoothLocus : Set X)ᶜ :=
  _root_.OAI.AlgebraicGeometry.Stratification.BasicLe.range_reducedClosedSubschemeι _

/-- 由泛光滑性可知，奇异点集是真子集。 -/
theorem singularLocusClosed_ne_top [PerfectField K] [IsReduced X] [Nonempty X] :
    _root_.OAI.AlgebraicGeometry.Stratification.Basic.singularLocusClosed f ≠ ⊤ := by
  obtain ⟨x, hx⟩ := f.dense_smoothLocus_of_perfectField.nonempty
  intro he
  have : x ∈ _root_.OAI.AlgebraicGeometry.Stratification.Basic.singularLocusClosed f := by rw [he]; trivial
  exact this hx

/-- 从约化不可约概形转到其奇异点集时，代数维数
严格下降。 -/
theorem topologicalKrullDim_reducedSingularLocus_lt [PerfectField K] [IsIntegral X]
    {n : ℕ} (hdim : topologicalKrullDim X ≤ n) :
    topologicalKrullDim (reducedSingularLocus f) < n :=
  _root_.OAI.Topology.Dimension.ClosedSubset.topologicalKrullDim_lt_of_isClosed_of_ne_univ (_root_.OAI.AlgebraicGeometry.Stratification.Basic.singularLocusClosed f).isClosed
    (fun he => singularLocusClosed_ne_top f (SetLike.coe_injective he)) hdim

/-- 每个光滑片段的维数均不超过任何包含它的闭集的维数。 -/
theorem topologicalKrullDim_reducedClosedSmoothPiece_le {S T : Closeds X} (hTS : T ≤ S) :
    topologicalKrullDim (_root_.OAI.AlgebraicGeometry.Stratification.BasicLe.reducedClosedSmoothPiece f T) ≤ topologicalKrullDim S := by
  calc
    _ ≤ topologicalKrullDim (_root_.OAI.AlgebraicGeometry.Stratification.Basic.reducedClosedSubscheme T) :=
      (_root_.OAI.AlgebraicGeometry.Stratification.Basic.reducedClosedStructureMap f T).smoothLocus.ι.isOpenEmbedding.isInducing.topologicalKrullDim_le
    _ ≤ topologicalKrullDim S :=
      (IsEmbedding.inclusion hTS).isInducing.topologicalKrullDim_le

/-- 若光滑复概形的代数维数小于 `m`，则每一点都有一个
标准光滑仿射邻域，其相对维数小于 `m`。 -/
theorem exists_affine_relativeDimension_lt_of_topologicalKrullDim_lt
    {Z : Scheme} (g : Z ⟶ Spec ↧ℂ) [Smooth g] {m : ℕ}
    (hdim : topologicalKrullDim Z < m) (z : Z) :
    ∃ (U : Z.Opens) (_ : IsAffineOpen U), z ∈ U ∧
      ∃ n : ℕ, n < m ∧
        (g.appLE ⊤ U (by simp)).hom.IsStandardSmoothOfRelativeDimension n := by
  obtain ⟨U, hU, hzU, hs⟩ := _root_.OAI.AlgebraicGeometry.ComplexPoint.SmoothCoordinates.Smooth.exists_affine_isStandardSmooth g z
  obtain ⟨n, hn⟩ := _root_.OAI.AlgebraicGeometry.Smooth.Equidimensional.RingHom.IsStandardSmooth.exists_isStandardSmoothOfRelativeDimension hs
  have : Nonempty U := ⟨⟨z, hzU⟩⟩
  have hdimU : topologicalKrullDim U = n := by
    rw [_root_.OAI.AlgebraicGeometry.Cycle.ComponentDimension.Scheme.topologicalKrullDim_eq_orderKrullDim U.toScheme]
    exact _root_.OAI.AlgebraicGeometry.Smooth.Equidimensional.orderKrullDim_eq_of_isStandardSmoothOfRelativeDimension g hU hn
  have hlt := U.ι.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans_lt hdim
  rw [hdimU] at hlt
  exact ⟨U, hU, hzU, n, by exact_mod_cast hlt, hn⟩

variable (Y : Over (Spec ↧ℂ))
  [IsIntegral Y.left] [Smooth Y.hom] [_root_.OAI.AlgebraicGeometry.Foundations.ProjectiveSpaceIs.IsProjective Y.hom]

/-- 对光滑 `d` 维复射影代数簇的一个余维为 `p` 的分支，其约化
奇异点集的代数维数严格小于 `d - p`。 -/
theorem topologicalKrullDim_cycleComponent_singularLocus_lt
    (x : Y.left) {d p : ℕ} [SmoothOfRelativeDimension d Y.hom]
    (hx : Order.coheight x = p) :
    topologicalKrullDim
      (reducedSingularLocus (_root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponentι Y.left x ≫ Y.hom)) < (d - p : ℕ) :=
  topologicalKrullDim_reducedSingularLocus_lt _
    (_root_.OAI.AlgebraicGeometry.Cycle.ComponentNormal.topologicalKrullDim_cycleComponent_le_sub Y x hx)

end

end

end OAI.AlgebraicGeometry.Smooth.SingularLocusDimension
