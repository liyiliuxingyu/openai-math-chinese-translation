/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Locus
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme

namespace OAI.AlgebraicGeometry.Stratification.Basic

open _root_.AlgebraicGeometry

/-!
# 约化闭子概形的有限光滑分解

给定域上的概形及其中一个闭子集，取相应的约化闭子概形，
去掉其光滑轨迹，并在剩余的闭子集上重复此过程。在下述
假设下，由诺特归纳法可知所得序列有限。相邻两个
闭子集的差集赋予诱导的约化概形结构后，都是光滑
局部闭子概形。
-/

noncomputable section

open _root_.CategoryTheory _root_.Topology _root_.TopologicalSpace

section

universe u

variable {X : Scheme.{u}}

/-- 设 `X` 为概形，`S` 为其底空间中的闭子集。这里给出由
`S` 的消没理想层定义的约化闭子概形。在每个仿射开集上，其环是
原环模去在 `S` 上消没的函数所成根理想的商环。 -/
def reducedClosedSubscheme (S : Closeds X) : Scheme :=
  (Scheme.IdealSheafData.vanishingIdeal S).subscheme

/-- 设 `X` 为概形，`S ⊆ X` 为闭子集。这里给出到 `X` 的闭浸入，
其源为由 `S` 的消没理想定义的约化子概形。在底空间上，它就是
`S` 的包含映射。 -/
def reducedClosedSubschemeι (S : Closeds X) : reducedClosedSubscheme S ⟶ X :=
  (Scheme.IdealSheafData.vanishingIdeal S).subschemeι

instance reducedClosedSubschemeι_isClosedImmersion (S : Closeds X) :
    IsClosedImmersion (reducedClosedSubschemeι S) := by
  change IsClosedImmersion (Scheme.IdealSheafData.vanishingIdeal S).subschemeι
  infer_instance

instance reducedClosedSubscheme_isReduced (S : Closeds X) :
    IsReduced (reducedClosedSubscheme S) := by
  let I := Scheme.IdealSheafData.vanishingIdeal S
  change IsReduced I.subscheme
  rw [IsReduced.iff_of_openCover I.subscheme I.subschemeCover.openCover]
  intro U
  let U' : X.affineOpens := U
  change IsReduced (Spec (.of (Γ(X, U') ⧸ I.ideal U')))
  rw [affine_isReduced_iff, ← Ideal.isRadical_iff_quotient_reduced]
  exact PrimeSpectrum.isRadical_vanishingIdeal _

variable {K : Type u} [Field K]
  (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f]

/-- 设 `f : X → Spec K` 是域 `K` 上的局部有限型概形，`S ⊆ X` 是
闭子集。这里给出 `S` 上约化子概形的结构态射，由
该子概形到 `X` 的包含映射与 `f` 复合而得。 -/
def reducedClosedStructureMap (S : Closeds X) :
    reducedClosedSubscheme S ⟶ Spec (.of K) :=
  reducedClosedSubschemeι S ≫ f

instance reducedClosedStructureMap_locallyOfFiniteType (S : Closeds X) :
    LocallyOfFiniteType (reducedClosedStructureMap f S) := by
  dsimp [reducedClosedStructureMap]
  infer_instance

/-- 设 `f : X → Spec K` 是域 `K` 上的局部有限型概形。这里给出
`f` 不光滑的点所成的闭子集，即其光滑轨迹这一开集的补集。 -/
def singularLocusClosed : Closeds X := f.smoothLocus.compl

/-- 设 `f : X → Spec K` 在域上局部有限型，`S ⊆ X` 为闭子集。取
`S` 上的约化子概形，去掉它在 `K` 上的光滑轨迹。这里给出剩余闭子集
在原空间 `X` 中的像。 -/
def reducedClosedSingularRemainder (S : Closeds X) : Closeds X :=
  ⟨reducedClosedSubschemeι S ''
    ((reducedClosedStructureMap f S).smoothLocus : Set (reducedClosedSubscheme S))ᶜ,
    (reducedClosedSubschemeι S).isClosedEmbedding.isClosedMap _
      (reducedClosedStructureMap f S).smoothLocus.isOpen.isClosed_compl⟩

/-- 设 `f : X → Spec K` 在域上局部有限型，`S ⊆ X` 为闭子集。令 `S₀ = S`。
为得到 `S_{k+1}`，赋予 `S_k` 约化概形结构，再去掉其在
`K` 上的光滑轨迹。这里给出由此得到的 `X` 的闭子集递减序列，
以自然数为指标。 -/
def reducedSmoothClosedFiltration (S : Closeds X) : ℕ → Closeds X
  | 0 => S
  | k + 1 => reducedClosedSingularRemainder f (reducedSmoothClosedFiltration S k)

local instance reducedSmoothStratificationWellFoundedRelation [NoetherianSpace X] :
    WellFoundedRelation (Closeds X) :=
  ⟨(· < ·), wellFounded_lt⟩

end

end

end OAI.AlgebraicGeometry.Stratification.Basic
