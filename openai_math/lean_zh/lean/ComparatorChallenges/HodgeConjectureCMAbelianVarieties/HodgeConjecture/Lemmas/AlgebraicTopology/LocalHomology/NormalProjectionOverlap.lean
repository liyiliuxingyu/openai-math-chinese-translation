/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import HodgeConjecture.Lemmas.AlgebraicTopology.LocalHomology.NormalProjectionCoclass
import HodgeConjecture.Lemmas.AlgebraicTopology.LocalHomology.HolomorphicNormalTransition

namespace OAI.AlgebraicTopology.LocalHomology.NormalProjectionOverlap

/-!
# 法向纤维与环境空间重叠区域上的相容性

借助法向纤维，两个法向投影均可通过去点空间对的映射
进行分解。因此，法向过渡映射下复定向的不变性除了给出抽象的
横截比较，还能推出环境空间中带支撑的上同调类相等。
-/

noncomputable section

open _root_.CategoryTheory _root_.Topology

section
namespace Singular

section Transverse

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  (c : ℕ) (t : OpenPartialHomeomorph (E × (Fin c → ℂ)) (E × (Fin c → ℂ)))
  (a : E) (ha : (a, 0) ∈ t.source)
  (hp : ∀ p ∈ t.source, (t p).2 = 0 ↔ p.2 = 0)
  (ht : AnalyticAt ℂ t (a, 0)) (hti : AnalyticAt ℂ t.symm (t (a, 0)))

include ha hp ht hti in
/-- 在任意指定的法向开邻域内都可得到法向定向的精确
不变性。因此可让横截空间对映射取值于选定的
公共环境邻域。 -/
theorem exists_open_normalTransition_localClass_invariance_within
    (U : Set (Fin c → ℂ)) (hU : IsOpen U) (h0U : 0 ∈ U)
    (hUt : U ⊆ _root_.OAI.AlgebraicTopology.LocalHomology.HolomorphicNormalTransition.Singular.normalTransitionDomain c t a) :
    ∃ (V : Set (Fin c → ℂ)) (hV : V ⊆ U)
      (hne : ∀ v, v ∈ V → v ≠ 0 → _root_.OAI.AlgebraicTopology.LocalHomology.HolomorphicNormalTransition.Singular.normalTransitionMap c t a v ≠ 0),
      IsOpen V ∧ 0 ∈ V ∧
      ∀ z : _root_.OAI.AlgebraicTopology.Singular.Cohomology.RelativeHomology ℚ (_root_.OAI.AlgebraicTopology.Singular.RelativePairExcision.neighborhoodPointComplementPair V 0) (2 * c),
        _root_.OAI.AlgebraicTopology.Singular.CohomologyTo.relativeHomologyMap ℚ (2 * c) (_root_.OAI.AlgebraicTopology.Singular.RelativePairExcision.neighborhoodPointComplementPairMap V 0) z =
          _root_.OAI.AlgebraicTopology.LocalHomology.ComplexClass.Singular.standardComplexLocalClass ℚ c →
        _root_.OAI.AlgebraicTopology.Singular.CohomologyTo.relativeHomologyMap ℚ (2 * c)
          (_root_.OAI.AlgebraicTopology.LocalHomology.ComplexClassDifferentiableInvariance.Singular.complexNeighborhoodPuncturedPairMapOf c V (_root_.OAI.AlgebraicTopology.LocalHomology.HolomorphicNormalTransition.Singular.normalTransitionMap c t a)
            ((_root_.OAI.AlgebraicTopology.LocalHomology.HolomorphicNormalTransition.Singular.normalTransitionMap_continuousOn c t a).mono (hV.trans hUt))
            hne) z = _root_.OAI.AlgebraicTopology.LocalHomology.ComplexClass.Singular.standardComplexLocalClass ℚ c := by
  let L := _root_.OAI.AlgebraicTopology.LocalHomology.HolomorphicNormalTransition.Singular.normalTransitionDerivativeEquiv t a ha hp ht hti
  let A := _root_.OAI.AlgebraicTopology.LocalHomology.ChartFundamentalClassInvariance.Singular.complexMatrixOfContinuousLinearMap c L.toContinuousLinearMap
  have hA := _root_.OAI.AlgebraicTopology.LocalHomology.ChartFundamentalClassInvariance.Singular.complexMatrixOfContinuousLinearMap_det_ne_zero c L.toContinuousLinearMap L.injective
  have hAL : (A.mulVecLin.toContinuousLinearMap : (Fin c → ℂ) →L[ℂ] (Fin c → ℂ)) =
      L.toContinuousLinearMap :=
    ContinuousLinearMap.ext (_root_.OAI.AlgebraicTopology.LocalHomology.ChartFundamentalClassInvariance.Singular.complexMatrixOfContinuousLinearMap_mulVec c L.toContinuousLinearMap)
  apply _root_.OAI.AlgebraicTopology.LocalHomology.ComplexClassDifferentiableInvariance.Singular.exists_open_complexDifferentiable_localClass_invariance c A hA U hU h0U
    (_root_.OAI.AlgebraicTopology.LocalHomology.HolomorphicNormalTransition.Singular.normalTransitionMap c t a) ((_root_.OAI.AlgebraicTopology.LocalHomology.HolomorphicNormalTransition.Singular.normalTransitionMap_continuousOn c t a).mono hUt)
    (_root_.OAI.AlgebraicTopology.LocalHomology.HolomorphicNormalTransition.Singular.normalTransitionMap_zero c t a ha hp)
  rw [hAL]
  exact _root_.OAI.AlgebraicTopology.LocalHomology.HolomorphicNormalTransition.Singular.normalTransition_hasFDerivAt t a ha hp ht hti

end Transverse

section Fiber

variable {M E : Type} [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  (c : ℕ) (e : OpenPartialHomeomorph M (E × (Fin c → ℂ)))
  (S : Set M) (hS : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0)
  (a : E) (W : Set M) (V : Set (Fin c → ℂ))
  (hV : ∀ v ∈ V, (a, v) ∈ e.target ∧ e.symm (a, v) ∈ W)

/-- 设 `e` 是拓扑空间 `M` 上取值于 `E × ℂ^c` 的坐标卡，它将子集 `S`
与第二个坐标为零的点集对应起来。固定 `a ∈ E`、`W ⊆ M` 和 `V ⊆ ℂ^c`，
使得对每个 `v ∈ V`，`(a,v)` 均属于坐标卡的像且 `e⁻¹(a,v) ∈ W`。空间对映射
`(V,V \ {0}) → (W,W \ S)` 将 `v` 映为 `e⁻¹(a,v)`。 -/
def chartNormalFiberPair :
    _root_.OAI.AlgebraicTopology.Singular.RelativePairExcision.neighborhoodPointComplementPair V 0 ⟶ _root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.neighborhoodSupportComplementPair W S :=
  have hc : Continuous (fun v : V => e.symm (a, v.1)) :=
    e.symm.continuousOn.comp_continuous (continuous_const.prodMk continuous_subtype_val)
      (fun v => (hV v.1 v.2).1)
  have hn (v : {v : V | v.1 ≠ 0}) : e.symm (a, v.1.1) ∉ S := by
    intro hs
    have hz := (hS _ (e.map_target (hV v.1.1 v.1.2).1)).mp hs
    rw [e.right_inv (hV v.1.1 v.1.2).1] at hz
    exact v.2 hz
  TopPair.ofHom
    (TopCat.ofHom ⟨fun v => ⟨e.symm (a, v.1), (hV v.1 v.2).2⟩, hc.subtype_mk _⟩)
    (TopCat.ofHom ⟨fun v => ⟨⟨e.symm (a, v.1.1), (hV v.1.1 v.1.2).2⟩, hn v⟩,
      (hc.comp continuous_subtype_val).subtype_mk _ |>.subtype_mk _⟩) (by ext v; rfl)

omit [NormedSpace ℝ E] in
/-- 在定义该纤维所用的坐标卡中，法向投影就是包含映射。 -/
theorem chartNormalFiber_comp_projection (hW : W ⊆ e.source) :
    chartNormalFiberPair c e S hS a W V hV ≫ _root_.OAI.AlgebraicTopology.LocalHomology.NormalProjectionCoclass.Singular.chartNormalProjectionPair E c e S hS W hW =
      _root_.OAI.AlgebraicTopology.Singular.RelativePairExcision.neighborhoodPointComplementPairMap V 0 := by
  apply MorphismProperty.Arrow.Hom.ext
  · ext v
    apply Subtype.ext
    exact congrArg Prod.snd (e.right_inv (hV v.1.1 v.1.2).1)
  · ext v
    exact congrArg Prod.snd (e.right_inv (hV v.1 v.2).1)

omit [NormedSpace ℝ E] in
/-- 在另一张坐标卡中，同一纤维的法向投影就是法向过渡映射。 -/
theorem chartNormalFiber_comp_other_projection
    (e' : OpenPartialHomeomorph M (E × (Fin c → ℂ)))
    (hS' : ∀ y ∈ e'.source, y ∈ S ↔ (e' y).2 = 0) (hW' : W ⊆ e'.source)
    (hf : ContinuousOn (_root_.OAI.AlgebraicTopology.LocalHomology.HolomorphicNormalTransition.Singular.normalTransitionMap c (e.symm.trans e') a) V)
    (hne : ∀ v, v ∈ V → v ≠ 0 → _root_.OAI.AlgebraicTopology.LocalHomology.HolomorphicNormalTransition.Singular.normalTransitionMap c (e.symm.trans e') a v ≠ 0) :
    chartNormalFiberPair c e S hS a W V hV ≫ _root_.OAI.AlgebraicTopology.LocalHomology.NormalProjectionCoclass.Singular.chartNormalProjectionPair E c e' S hS' W hW' =
      _root_.OAI.AlgebraicTopology.LocalHomology.ComplexClassDifferentiableInvariance.Singular.complexNeighborhoodPuncturedPairMapOf c V (_root_.OAI.AlgebraicTopology.LocalHomology.HolomorphicNormalTransition.Singular.normalTransitionMap c (e.symm.trans e') a)
        hf hne := rfl

end Fiber

section Overlap

variable {M E : Type} [TopologicalSpace M] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedSpace ℂ E]
  (c : ℕ) (e e' : OpenPartialHomeomorph M (E × (Fin c → ℂ)))
  (S : Set M) (hS : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0)
  (hS' : ∀ y ∈ e'.source, y ∈ S ↔ (e' y).2 = 0)
  (x : M) (hx : x ∈ e.source) (h0 : (e x).2 = 0)

include hS hS' in
omit [NormedSpace ℝ E] [NormedSpace ℂ E] in
/-- 两张坐标卡拉平的是同一个支撑集，由此得到过渡映射的零平面判据。 -/
theorem supportChartTransition_preserves_plane (v : E × (Fin c → ℂ))
    (hv : v ∈ (e.symm.trans e').source) :
    (e.symm.trans e' v).2 = 0 ↔ v.2 = 0 := by
  have h1 := hS (e.symm v) (e.map_target hv.1)
  rw [e.right_inv hv.1] at h1
  exact (hS' (e.symm v) hv.2).symm.trans h1

include h0 in
/-- 在具有上述模型且同时包含于两张坐标卡定义域中的环境邻域上，
两个法向投影给出的上同调类相同。证明将两个投影都通过同一条
法向纤维分解，并应用复法向过渡映射的定向定理。 -/
theorem chartNormalProjectionCoclass_eq_on_flattenedNeighborhood
    (hW' : (_root_.OAI.AlgebraicTopology.LocalHomology.FlattenedSupport.Singular.flattenedSupportNeighborhood E c e x hx : Set M) ⊆ e'.source)
    (ht : AnalyticAt ℂ (e.symm.trans e') (e x))
    (hti : AnalyticAt ℂ (e.symm.trans e').symm ((e.symm.trans e') (e x))) :
    _root_.OAI.AlgebraicTopology.LocalHomology.NormalProjectionCoclass.Singular.chartNormalProjectionCoclass E c e S hS (_root_.OAI.AlgebraicTopology.LocalHomology.FlattenedSupport.Singular.flattenedSupportNeighborhood E c e x hx)
      (_root_.OAI.AlgebraicTopology.LocalHomology.FlattenedSupport.Singular.flattenedSupportNeighborhood_subset_source E c e x hx) =
    _root_.OAI.AlgebraicTopology.LocalHomology.NormalProjectionCoclass.Singular.chartNormalProjectionCoclass E c e' S hS' (_root_.OAI.AlgebraicTopology.LocalHomology.FlattenedSupport.Singular.flattenedSupportNeighborhood E c e x hx) hW' := by
  let W := _root_.OAI.AlgebraicTopology.LocalHomology.FlattenedSupport.Singular.flattenedSupportNeighborhood E c e x hx
  let a := (e x).1
  let t := e.symm.trans e'
  have hex : e x = (a, (0 : Fin c → ℂ)) := Prod.ext rfl h0
  have h0t : (a, 0) ∈ t.source := by
    rw [← hex]
    refine ⟨e.map_source hx, ?_⟩
    change e.symm (e x) ∈ e'.source
    rw [e.left_inv hx]
    exact hW' (_root_.OAI.AlgebraicTopology.LocalHomology.FlattenedSupport.Singular.mem_flattenedSupportNeighborhood E c e x hx)
  have hp := supportChartTransition_preserves_plane c e e' S hS hS'
  have hta : AnalyticAt ℂ t (a, 0) := hex ▸ ht
  have htia : AnalyticAt ℂ t.symm (t (a, 0)) := hex ▸ hti
  let U : Set (Fin c → ℂ) := {v | (a, v) ∈ e.target ∧ e.symm (a, v) ∈ W}
  have hU : IsOpen U :=
    (e.isOpen_inter_preimage_symm W.isOpen).preimage (continuous_const.prodMk continuous_id)
  have h0U : 0 ∈ U := by
    change (a, 0) ∈ e.target ∧ e.symm (a, 0) ∈ W
    rw [← hex, e.left_inv hx]
    exact ⟨e.map_source hx, _root_.OAI.AlgebraicTopology.LocalHomology.FlattenedSupport.Singular.mem_flattenedSupportNeighborhood E c e x hx⟩
  have hUt : U ⊆ _root_.OAI.AlgebraicTopology.LocalHomology.HolomorphicNormalTransition.Singular.normalTransitionDomain c t a := fun _ hv => ⟨hv.1, hW' hv.2⟩
  obtain ⟨V, hV, hne, hVo, h0V, hclass⟩ :=
    exists_open_normalTransition_localClass_invariance_within c t a h0t hp hta htia U hU h0U hUt
  have hfiber : ∀ v ∈ V, (a, v) ∈ e.target ∧ e.symm (a, v) ∈ W := fun _ hv => hV hv
  let F := chartNormalFiberPair c e S hS a W V hfiber
  obtain ⟨z, hz⟩ := (_root_.OAI.AlgebraicTopology.Singular.RelativePairExcision.neighborhoodPointComplement_relativeHomologyMap_bijective
    V 0 hVo h0V (2 * c)).2 (_root_.OAI.AlgebraicTopology.LocalHomology.ComplexClass.Singular.standardComplexLocalClass ℚ c)
  have hFz : _root_.OAI.AlgebraicTopology.Singular.CohomologyTo.relativeHomologyMap ℚ (2 * c) F z =
      _root_.OAI.AlgebraicTopology.LocalHomology.FlattenedSupport.Singular.flattenedSupportNormalClass E c e x hx S hS h0 := by
    apply _root_.OAI.AlgebraicTopology.LocalHomology.NormalProjectionTop.Singular.chartNormalProjection_relativeHomologyMap_injective E c e S hS x hx h0
    rw [_root_.OAI.AlgebraicTopology.LocalHomology.NormalProjectionTop.Singular.chartNormalProjection_normalClass, ← LinearMap.comp_apply, ← _root_.OAI.AlgebraicTopology.Singular.CohomologyTo.relativeHomologyMap_comp]
    change _root_.OAI.AlgebraicTopology.Singular.CohomologyTo.relativeHomologyMap ℚ (2 * c)
      (chartNormalFiberPair c e S hS a W V hfiber ≫ _root_.OAI.AlgebraicTopology.LocalHomology.NormalProjectionCoclass.Singular.chartNormalProjectionPair E c e S hS W _) z = _
    rw [chartNormalFiber_comp_projection]
    exact hz
  have hvalue : _root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeCohomologyEquivDualHomology ℚ
      (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.neighborhoodSupportComplementPair (W : Set M) S) (2 * c)
      (_root_.OAI.AlgebraicTopology.LocalHomology.NormalProjectionCoclass.Singular.chartNormalProjectionCoclass E c e' S hS' W hW')
      (_root_.OAI.AlgebraicTopology.LocalHomology.FlattenedSupport.Singular.flattenedSupportNormalClass E c e x hx S hS h0) = 1 := by
    rw [← hFz, _root_.OAI.AlgebraicTopology.LocalHomology.NormalProjectionCoclass.Singular.chartNormalProjectionCoclass,
      _root_.OAI.AlgebraicTopology.Singular.CohomologyTo.relativeCohomologyEquivDualHomology_relativeCohomologyMap,
      _root_.OAI.AlgebraicGeometry.Cycle.LocalPurityOf.AlgebraicTopology.Singular.relativeCohomologyEquivDualHomology_normalizedRelativeCoclass,
      ← LinearMap.comp_apply (_root_.OAI.AlgebraicTopology.Singular.CohomologyTo.relativeHomologyMap ℚ (2 * c)
      (_root_.OAI.AlgebraicTopology.LocalHomology.NormalProjectionCoclass.Singular.chartNormalProjectionPair E c e' S hS' W hW')), ← _root_.OAI.AlgebraicTopology.Singular.CohomologyTo.relativeHomologyMap_comp]
    change _root_.OAI.AlgebraicGeometry.Cycle.LocalPurity.AlgebraicTopology.Singular.normalizedDual (_root_.OAI.AlgebraicTopology.LocalHomology.ComplexClass.Singular.standardComplexLocalClass ℚ c)
        (_root_.OAI.AlgebraicTopology.LocalHomology.ChartFundamentalClassGenerator.Singular.standardComplexLocalClass_ne_zero_for_chart c)
      (_root_.OAI.AlgebraicTopology.Singular.CohomologyTo.relativeHomologyMap ℚ (2 * c)
        (chartNormalFiberPair c e S hS a W V hfiber ≫ _root_.OAI.AlgebraicTopology.LocalHomology.NormalProjectionCoclass.Singular.chartNormalProjectionPair E c e' S hS' W hW') z) = 1
    rw [chartNormalFiber_comp_other_projection c e S hS a W V hfiber e' hS' hW'
      ((_root_.OAI.AlgebraicTopology.LocalHomology.HolomorphicNormalTransition.Singular.normalTransitionMap_continuousOn c t a).mono (hV.trans hUt))
      hne, hclass z hz, _root_.OAI.AlgebraicGeometry.Cycle.LocalPurityOf.AlgebraicTopology.Singular.normalizedDual_apply_self]
  exact (_root_.OAI.AlgebraicTopology.LocalHomology.NormalProjectionTop.Singular.chartNormalProjectionCoclass_unique E c e S hS x hx h0 _ hvalue).symm

include hx h0 in
/-- 证明在充分小的公共开邻域上，环境空间中的类在重叠区域上一致。局部类
由法向空间对模型构造，证明中检验了它在过渡映射下满足的精确
归一化条件。 -/
theorem exists_open_chartNormalProjectionCoclass_eq (hx' : x ∈ e'.source)
    (ht : AnalyticAt ℂ (e.symm.trans e') (e x))
    (hti : AnalyticAt ℂ (e.symm.trans e').symm ((e.symm.trans e') (e x))) :
    ∃ (W : TopologicalSpace.Opens M) (hW : (W : Set M) ⊆ e.source)
      (hW' : (W : Set M) ⊆ e'.source), x ∈ W ∧
      _root_.OAI.AlgebraicTopology.LocalHomology.NormalProjectionCoclass.Singular.chartNormalProjectionCoclass E c e S hS W hW =
        _root_.OAI.AlgebraicTopology.LocalHomology.NormalProjectionCoclass.Singular.chartNormalProjectionCoclass E c e' S hS' W hW' := by
  let er := e.restrOpen e'.source e'.open_source
  have hxr : x ∈ er.source := ⟨hx, hx'⟩
  have hSr : ∀ y ∈ er.source, y ∈ S ↔ (er y).2 = 0 := fun y hy => hS y hy.1
  let W := _root_.OAI.AlgebraicTopology.LocalHomology.FlattenedSupport.Singular.flattenedSupportNeighborhood E c er x hxr
  have hWr := _root_.OAI.AlgebraicTopology.LocalHomology.FlattenedSupport.Singular.flattenedSupportNeighborhood_subset_source E c er x hxr
  have hW : (W : Set M) ⊆ e.source := fun _ hy => (hWr hy).1
  have hW' : (W : Set M) ⊆ e'.source := fun _ hy => (hWr hy).2
  exact ⟨W, hW, hW', _root_.OAI.AlgebraicTopology.LocalHomology.FlattenedSupport.Singular.mem_flattenedSupportNeighborhood E c er x hxr,
    chartNormalProjectionCoclass_eq_on_flattenedNeighborhood c er e' S hSr hS' x hxr h0 hW' ht hti⟩

end Overlap

end Singular
end

end

end OAI.AlgebraicTopology.LocalHomology.NormalProjectionOverlap
