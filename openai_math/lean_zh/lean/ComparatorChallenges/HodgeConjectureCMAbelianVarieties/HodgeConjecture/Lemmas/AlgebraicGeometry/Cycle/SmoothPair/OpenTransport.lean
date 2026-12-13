/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Local.LocalHomology
import HodgeConjecture.Lemmas.AlgebraicGeometry.ClosedImmersion.SourceOpen
import HodgeConjecture.Definitions.AlgebraicTopology.Support.NeighborhoodPairImage

namespace OAI.AlgebraicGeometry.Cycle.SmoothPairOpenTransport

open _root_.AlgebraicGeometry

/-!
# 从环境开集向外传递的局部纯性邻域

法邻域的构造只用到光滑几何。本模块将有关支撑的空间对
沿开嵌入传递，使得上同调仍可利用原环境空间上的
分解来计算。关于点属于支撑的恒等式是纯粹的
拓扑结论。
-/

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Topology _root_.TopologicalSpace

section
namespace ComplexPoint

open _root_.OAI.AlgebraicTopology.Singular

variable (X Y : Over (Spec ↧ℂ))
  (i : Y ⟶ X) (m d : ℕ)
  [SmoothOfRelativeDimension m Y.hom] [SmoothOfRelativeDimension d X.hom]
  [IsClosedImmersion i.left]

/-- 可在任意辅助的光滑环境开集内计算法邻域，
再将它们传递到原来的拓扑环境空间中。 -/
theorem _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.exists_smoothClosedSupportImageNeighborhood
    {M : Type} [TopologicalSpace M]
    (f : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X → M) (hf : IsOpenEmbedding f) (S : Set M)
    (hS : f ⁻¹' S = Set.range (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map i))
    (z : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint Y) (V : Opens M) (hzV : f (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map i z) ∈ V) :
    ∃ W : Opens M, W ≤ V ∧ f (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map i z) ∈ W ∧
      ∀ n : ℕ, n ≠ 2 * (d - m) →
        IsZero (ModuleCat.of ℚ (_root_.OAI.AlgebraicTopology.Singular.Cohomology.RelativeCohomology ℚ
          (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.neighborhoodSupportComplementPair (W : Set M) S) n)) := by
  let V' : Opens (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X) := ⟨f ⁻¹' V, V.isOpen.preimage hf.continuous⟩
  let W' := _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.smoothClosedSupportNeighborhood X Y i m d z V' hzV
  let W : Opens M := ⟨f '' (W' : Set (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X)), hf.isOpenMap _ W'.isOpen⟩
  refine ⟨W, ?_, ?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.smoothClosedSupportNeighborhood_le X Y i m d z V' hzV hw
  · exact ⟨_, _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.mem_smoothClosedSupportNeighborhood X Y i m d z V' hzV, rfl⟩
  · intro n hn
    let : Subsingleton (_root_.OAI.AlgebraicTopology.Singular.Cohomology.RelativeCohomology ℚ
        (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.neighborhoodSupportComplementPair (W' : Set (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X))
          (Set.range (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map i))) n) :=
      ModuleCat.subsingleton_of_isZero
        (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.smoothClosedSupportRelativeCohomology_isZero_of_ne X Y i m d z V' hzV n hn)
    let e := _root_.OAI.AlgebraicTopology.Support.NeighborhoodPairImage.Singular.neighborhoodSupportPairImageCohomologyEquiv f hf.isEmbedding W'
      (Set.range (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map i)) S (fun w _ => by
        rw [← hS]
        rfl) n
    let : Subsingleton (_root_.OAI.AlgebraicTopology.Singular.Cohomology.RelativeCohomology ℚ
        (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.neighborhoodSupportComplementPair (W : Set M) S) n) := e.injective.subsingleton
    exact ModuleCat.isZero_of_subsingleton _

omit [SmoothOfRelativeDimension m Y.hom] in
/-- 只需考虑源空间中维数固定的开集。从目标空间删去舍弃部分的
闭像即可对目标作相应限制，而所得的邻域与空间对均位于原环境解析
空间中。 -/
theorem _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.exists_smoothClosedSourceOpenNeighborhood
    (A : Y.left.Opens) [SmoothOfRelativeDimension m (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.openScheme Y A).hom]
    (z : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.openScheme Y A))
    (V : Opens (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X))
    (hzV : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.openInclusion Y A ≫ i) z ∈ V) :
    ∃ W : Opens (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X), W ≤ V ∧
      _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.openInclusion Y A ≫ i) z ∈ W ∧
      ∀ n : ℕ, n ≠ 2 * (d - m) →
        IsZero (ModuleCat.of ℚ (_root_.OAI.AlgebraicTopology.Singular.Cohomology.RelativeCohomology ℚ
          (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.neighborhoodSupportComplementPair (W : Set (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X))
            (Set.range (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map i))) n)) := by
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth d X.hom
  let T := _root_.OAI.AlgebraicGeometry.ClosedImmersion.SourceOpen.closedImmersionSourceOpenTarget i.left A
  let j := _root_.OAI.AlgebraicGeometry.ClosedImmersion.SourceOpen.closedImmersionSourceOpenLift i.left A
  have hj : j ≫ (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.openScheme X T).hom = (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.openScheme Y A).hom := by
    change j ≫ (T.ι ≫ X.hom) = A.ι ≫ Y.hom
    rw [← Category.assoc, _root_.OAI.AlgebraicGeometry.ClosedImmersion.SourceOpen.closedImmersionSourceOpenLift_ι, Category.assoc, i.w]
  let jOver : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.openScheme Y A ⟶ _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.openScheme X T := Over.homMk j hj
  let : IsClosedImmersion jOver.left :=
    _root_.OAI.AlgebraicGeometry.ClosedImmersion.SourceOpen.closedImmersionSourceOpenLift_isClosedImmersion i.left A
  have : SmoothOfRelativeDimension d (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.openScheme X T).hom := by
    change SmoothOfRelativeDimension d (T.ι ≫ X.hom)
    simpa only [Nat.zero_add] using smoothOfRelativeDimension_comp 0 d T.ι X.hom
  have : Smooth (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.openScheme X T).hom :=
    SmoothOfRelativeDimension.smooth d (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.openScheme X T).hom
  let f := _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.openInclusion X T)
  have hS : f ⁻¹' Set.range (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map i) = Set.range (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map jOver) := by
    rw [_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.range_map_of_isImmersion_of_comm X Y i,
      _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.range_map_of_isImmersion_of_comm (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.openScheme X T) (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.openScheme Y A) jOver]
    change _ = (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.underlying : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.openScheme X T) →
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.openScheme X T).left) ⁻¹' Set.range j
    rw [_root_.OAI.AlgebraicGeometry.ClosedImmersion.SourceOpen.range_closedImmersionSourceOpenLift i.left A]
    rfl
  have he : f (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map jOver z) = _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.openInclusion Y A ≫ i) z := by
    change _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.openInclusion X T) (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map jOver z) = _
    rw [← _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map_comp_apply]
    exact congrArg (fun k ↦ _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map k z)
      (Over.OverMorphism.ext (_root_.OAI.AlgebraicGeometry.ClosedImmersion.SourceOpen.closedImmersionSourceOpenLift_ι i.left A))
  obtain ⟨W, hWV, hzW, hW⟩ := _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.exists_smoothClosedSupportImageNeighborhood
    (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.openScheme X T) (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.openScheme Y A) jOver m d f
    (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.isOpenEmbedding_map_open X T) (Set.range (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map i)) hS z V (he ▸ hzV)
  exact ⟨W, hWV, he ▸ hzW, hW⟩

omit [SmoothOfRelativeDimension m Y.hom] in
/-- 将源空间内固定维数开集上的计算沿另一个开嵌入继续传递。
较大环境空间中的逐级闭支撑使用的正是这一形式。 -/
theorem _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.exists_smoothClosedSourceOpenImageNeighborhood
    {M : Type} [TopologicalSpace M]
    (f : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X → M) (hf : IsOpenEmbedding f) (S : Set M)
    (hS : f ⁻¹' S = Set.range (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map i))
    (A : Y.left.Opens) [SmoothOfRelativeDimension m (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.openScheme Y A).hom]
    (z : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.openScheme Y A))
    (V : Opens M)
    (hzV : f (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.openInclusion Y A ≫ i) z) ∈ V) :
    ∃ W : Opens M, W ≤ V ∧
      f (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.openInclusion Y A ≫ i) z) ∈ W ∧
      ∀ n : ℕ, n ≠ 2 * (d - m) →
        IsZero (ModuleCat.of ℚ (_root_.OAI.AlgebraicTopology.Singular.Cohomology.RelativeCohomology ℚ
          (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.neighborhoodSupportComplementPair (W : Set M) S) n)) := by
  let V' : Opens (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X) := ⟨f ⁻¹' V, V.isOpen.preimage hf.continuous⟩
  obtain ⟨W', hW'V', hzW', hW'⟩ := _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.exists_smoothClosedSourceOpenNeighborhood
    X Y i m d A z V' hzV
  let W : Opens M := ⟨f '' (W' : Set (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X)), hf.isOpenMap _ W'.isOpen⟩
  refine ⟨W, ?_, ⟨_, hzW', rfl⟩, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact hW'V' hw
  · intro n hn
    let : Subsingleton (_root_.OAI.AlgebraicTopology.Singular.Cohomology.RelativeCohomology ℚ
        (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.neighborhoodSupportComplementPair (W' : Set (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X))
          (Set.range (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map i))) n) := ModuleCat.subsingleton_of_isZero (hW' n hn)
    let e := _root_.OAI.AlgebraicTopology.Support.NeighborhoodPairImage.Singular.neighborhoodSupportPairImageCohomologyEquiv f hf.isEmbedding W'
      (Set.range (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map i)) S (fun w _ => by rw [← hS]; rfl) n
    let : Subsingleton (_root_.OAI.AlgebraicTopology.Singular.Cohomology.RelativeCohomology ℚ
        (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.neighborhoodSupportComplementPair (W : Set M) S) n) := e.injective.subsingleton
    exact ModuleCat.isZero_of_subsingleton _

end ComplexPoint
end

end

end OAI.AlgebraicGeometry.Cycle.SmoothPairOpenTransport
