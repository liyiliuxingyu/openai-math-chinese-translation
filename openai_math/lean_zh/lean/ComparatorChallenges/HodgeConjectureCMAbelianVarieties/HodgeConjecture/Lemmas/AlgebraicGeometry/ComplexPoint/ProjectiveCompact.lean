/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ClosedImmersion
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective

import HodgeConjecture.Mathlib.CategoryTheory.ConcreteCategory.Notation

namespace OAI.AlgebraicGeometry.ComplexPoint.ProjectiveCompact

open _root_.AlgebraicGeometry

/-!
# 射影复概形在解析拓扑下的紧性

复概形的一个射影表示是到射影空间概形的闭浸入。
因此，它在复点空间上诱导到射影空间的复点空间的拓扑闭嵌入，
而后者在解析拓扑下是紧的。

由此可知，任意射影复概形的复点集在解析拓扑下构成紧空间。
-/

section

open _root_.CategoryTheory Opposite _root_.TopologicalSpace _root_.Topology

section

namespace ProjectiveSpace.Presentation

/-- 将射影表示中的浸入视为复数基概形上的态射。 -/
noncomputable abbrev overImmersion {X : Scheme} {f : X ⟶ Spec ↧ℂ}
    (P : _root_.OAI.AlgebraicGeometry.Foundations.ProjectiveSpaceIs.ProjectiveSpace.Presentation f) :
    Over.mk f ⟶
      Over.mk (_root_.OAI.AlgebraicGeometry.Foundations.ProjectiveSpaceIs.ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) (Spec ↧ℂ)) :=
  Over.homMk P.immersion P.immersion_toBase

/-- 显式射影表示在复点空间上诱导的连续映射。 -/
noncomputable def analyticImmersion {X : Scheme} {f : X ⟶ Spec ↧ℂ}
    (P : _root_.OAI.AlgebraicGeometry.Foundations.ProjectiveSpaceIs.ProjectiveSpace.Presentation f) :
    @ContinuousMap (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint (Over.mk f))
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint (Over.mk (_root_.OAI.AlgebraicGeometry.Foundations.ProjectiveSpaceIs.ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) (Spec ↧ℂ))))
      _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.analyticTopology _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.analyticTopology :=
  _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.continuousMap (overImmersion P)

/-- 显式射影表示诱导的解析映射是拓扑
闭嵌入。 -/
lemma analyticImmersion_isClosedEmbedding {X : Scheme} {f : X ⟶ Spec ↧ℂ}
    (P : _root_.OAI.AlgebraicGeometry.Foundations.ProjectiveSpaceIs.ProjectiveSpace.Presentation f) :
    @IsClosedEmbedding (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint (Over.mk f))
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint (Over.mk (_root_.OAI.AlgebraicGeometry.Foundations.ProjectiveSpaceIs.ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) (Spec ↧ℂ))))
      _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.analyticTopology _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.analyticTopology (analyticImmersion P) := by
  let : IsClosedImmersion (overImmersion P).left := P.isClosedImmersion
  exact _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.isClosedEmbedding_map_of_closedImmersion (overImmersion P)

/-- 具有显式射影表示的概形的复点集在解析拓扑下构成紧空间。 -/
theorem complexPoint_compactSpace {X : Scheme} {f : X ⟶ Spec ↧ℂ}
    (P : _root_.OAI.AlgebraicGeometry.Foundations.ProjectiveSpaceIs.ProjectiveSpace.Presentation f) :
    @CompactSpace (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint (Over.mk f)) _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.analyticTopology := by
  exact (analyticImmersion_isClosedEmbedding P).compactSpace

end ProjectiveSpace.Presentation

namespace IsProjective

/-- 射影复概形的复点集在解析拓扑下构成紧空间。 -/
noncomputable instance _root_.OAI.AlgebraicGeometry.Foundations.ProjectiveSpaceIs.IsProjective.complexPoint_compactSpace {X : Over (Spec ↧ℂ)}
    [h : _root_.OAI.AlgebraicGeometry.Foundations.ProjectiveSpaceIs.IsProjective X.hom] : CompactSpace (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X) :=
  _root_.OAI.AlgebraicGeometry.ComplexPoint.ProjectiveCompact.ProjectiveSpace.Presentation.complexPoint_compactSpace
    (Classical.choice h.nonempty_presentation)

end IsProjective

end

end

end OAI.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
