/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import HodgeConjecture.Definitions.AlgebraicGeometry.Stratification.Analytification

import HodgeConjecture.Mathlib.CategoryTheory.ConcreteCategory.Notation
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

namespace OAI.AlgebraicGeometry.Stratification.AnalytificationIs

open _root_.AlgebraicGeometry

/-!
# 光滑分解的复点

以下引理涉及下列模块中的定义
`HodgeConjecture.Definitions.AlgebraicGeometry.Stratification.Analytification`。
-/

/-! ### 仅用于证明的构造 -/

noncomputable section

open _root_.CategoryTheory _root_.Topology _root_.TopologicalSpace

section
namespace ComplexPoint

variable (X : Over (Spec ↧ℂ)) {Y : Over (Spec ↧ℂ)}

variable [LocallyOfFiniteType X.hom] [NoetherianSpace X.left]

/-- 将约化光滑分层的包含映射封装为复数域上的态射。 -/
def _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.reducedClosedSmoothPieceMap (T : Closeds X.left) :
    Over.mk (_root_.OAI.AlgebraicGeometry.Stratification.BasicLe.reducedClosedSmoothPieceι X.hom T ≫ X.hom) ⟶ X :=
  Over.homMk (_root_.OAI.AlgebraicGeometry.Stratification.BasicLe.reducedClosedSmoothPieceι X.hom T) rfl

instance _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.reducedClosedSmoothPieceMap_isImmersion (T : Closeds X.left) :
    IsImmersion (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.reducedClosedSmoothPieceMap X T).left := by
  change IsImmersion (_root_.OAI.AlgebraicGeometry.Stratification.BasicLe.reducedClosedSmoothPieceι X.hom T)
  infer_instance

end ComplexPoint
end

end

noncomputable section

open _root_.CategoryTheory _root_.Topology _root_.TopologicalSpace

section
namespace ComplexPoint

variable (X : Over (Spec ↧ℂ)) {Y : Over (Spec ↧ℂ)}

/-- 赋予复点集解析拓扑时，将每个复点映到其底层 Zariski 点的遗忘映射
是连续的。 -/
theorem _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.continuous_underlying_to_zariski :
    Continuous (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.underlying : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X → X.left) := by
  rw [continuous_def]
  exact fun S hS => _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.isOpen_overOpen ⟨S, hS⟩

/-- 局部闭子概形的复点集的像恰为底层概形点位于该子概形的像中
的所有复点所成的集合。 -/
theorem _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.range_map_of_isImmersion (i : Y ⟶ X)
    [IsImmersion i.left] [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom] :
    Set.range (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map i) =
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.underlying : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X → X.left) ⁻¹' Set.range i.left := by
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨w.underlying, rfl⟩
  · rintro ⟨y, hy⟩
    have hyclosed : IsClosed ({y} : Set Y.left) := by
      have h := ((pointEquivClosedPoint X.hom) ⟨z.left, z.w⟩).2.preimage i.left.continuous
      change IsClosed (i.left ⁻¹' ({z.underlying} : Set X.left)) at h
      have he : i.left ⁻¹' ({z.underlying} : Set X.left) = {y} := by
        rw [← hy]
        ext a
        exact i.left.isEmbedding.injective.eq_iff
      rwa [he] at h
    let p := (pointEquivClosedPoint Y.hom).symm ⟨y, hyclosed⟩
    let w : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint Y := Over.homMk p.1 p.2
    refine ⟨w, ?_⟩
    apply Over.OverMorphism.ext
    have heq :
        (⟨(_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map i w).left, (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map i w).w⟩ :
          {q : Spec ↧ℂ ⟶ X.left // q ≫ X.hom = 𝟙 _}) = ⟨z.left, z.w⟩ := by
      apply (pointEquivClosedPoint X.hom).injective
      apply Subtype.ext
      change i.left w.underlying = z.underlying
      have hw : w.underlying = y :=
        congrArg Subtype.val
          ((pointEquivClosedPoint Y.hom).apply_symm_apply ⟨y, hyclosed⟩)
      rw [hw]
      exact hy
    exact congrArg Subtype.val heq

end ComplexPoint
end

end

end OAI.AlgebraicGeometry.Stratification.AnalytificationIs
