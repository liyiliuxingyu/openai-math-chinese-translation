/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import HodgeConjecture.Lemmas.AlgebraicGeometry.ClosedImmersion.AnalyticLeftInverse
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ClosedImmersion
import HodgeConjecture.Mathlib.Analysis.Calculus.SplitDerivativeNormalChart

namespace OAI.AlgebraicGeometry.ClosedImmersion.NormalCoordinates

open _root_.AlgebraicGeometry

/-!
# 光滑概形之间闭浸入的法向坐标

这里的导数投影来自代数坐标截面的提升。随后利用反函数定理
构造法向坐标图。最后，利用拓扑嵌入定理
排除远处分支，并将整个局部解析支集刻画为
法向坐标的零点集。
-/

noncomputable section

open _root_.CategoryTheory _root_.Topology Filter

section
namespace ComplexPoint

variable (X Y : Over (Spec ↧ℂ))
  (i : Y ⟶ X) (m d : ℕ)
  [SmoothOfRelativeDimension m Y.hom] [SmoothOfRelativeDimension d X.hom]
  [IsClosedImmersion i.left] (z : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint Y)

/-- 设 `i : Y → X` 为 `ℂ` 上两个光滑概形之间的闭浸入，二者的维数分别为 `m`
和 `d`，且 `z ∈ Y(ℂ)`。在选定的解析坐标图中，`i` 的导数是
单射的复线性映射 `ℂ^m → ℂ^d`。这里选取一个连续复线性左逆
`P : ℂ^d → ℂ^m`，使得 `P ∘ D i = id`。 -/
def _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.closedImmersionDerivativeProjection : (Fin d → ℂ) →L[ℂ] (Fin m → ℂ) :=
  (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.exists_leftInverse_fderiv_inclusionInComplexCharts
    X Y i m d z).choose

theorem _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.closedImmersionDerivativeProjection_leftInverse :
    (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.closedImmersionDerivativeProjection X Y i m d z).comp
      (fderiv ℂ (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.inclusionInComplexCharts X Y i m d z)
        (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.localChart Y m z z)) = ContinuousLinearMap.id ℂ (Fin m → ℂ) :=
  (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.exists_leftInverse_fderiv_inclusionInComplexCharts
    X Y i m d z).choose_spec

/-- 设 `i : Y → X` 为维数分别为 `m,d` 的光滑复概形之间的闭浸入，且 `z
∈ Y(ℂ)`。在选定的坐标图中记 `g = e_X ∘ i ∘ e_Y⁻¹` 及 `a = e_Y(z)`。设已选定的
复线性映射 `P` 是 `Dg(a)` 的左逆，则局部同胚 `ℂ^m × ker P → ℂ^d` 的表达式为
`(v,w) ↦ g(v)+w`，该表达式在 `(a,0)` 附近成立。 -/
def _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.closedImmersionNormalChart :
    OpenPartialHomeomorph
      ((Fin m → ℂ) ×
        (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.closedImmersionDerivativeProjection X Y i m d z).ker)
      (Fin d → ℂ) :=
  (_root_.OAI.Analysis.Foundations.SplitDerivativeNormalChart.HasStrictFDerivAt.normalChart (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.analyticAt_inclusionInComplexCharts X Y i m d z).hasStrictFDerivAt)
    (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.closedImmersionDerivativeProjection X Y i m d z)
    (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.closedImmersionDerivativeProjection_leftInverse X Y i m d z)

@[simp] theorem _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.closedImmersionNormalChart_apply
    (v : (Fin m → ℂ) ×
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.closedImmersionDerivativeProjection X Y i m d z).ker) :
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.closedImmersionNormalChart X Y i m d z v =
      _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.inclusionInComplexCharts X Y i m d z v.1 + v.2 := rfl

theorem _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.closedImmersionNormalChart_mem_source :
    (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.localChart Y m z z, 0) ∈
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.closedImmersionNormalChart X Y i m d z).source :=
  (_root_.OAI.Analysis.Foundations.SplitDerivativeNormalChart.HasStrictFDerivAt.normalChart_mem_source (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.analyticAt_inclusionInComplexCharts X Y i m d z).hasStrictFDerivAt) _ _

theorem _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.closedImmersionNormalChart_mem_target :
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.localChart X d (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map i z) (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map i z) ∈
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.closedImmersionNormalChart X Y i m d z).target := by
  simpa only [_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.closedImmersionNormalChart, _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.inclusionInComplexCharts_at_center] using
    (_root_.OAI.Analysis.Foundations.SplitDerivativeNormalChart.HasStrictFDerivAt.normalChart_mem_target (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.analyticAt_inclusionInComplexCharts X Y i m d z).hasStrictFDerivAt)
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.closedImmersionDerivativeProjection X Y i m d z)
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.closedImmersionDerivativeProjection_leftInverse X Y i m d z)

@[simp] theorem _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.closedImmersionNormalChart_symm_center :
    (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.closedImmersionNormalChart X Y i m d z).symm
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.localChart X d (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map i z) (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map i z)) =
        (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.localChart Y m z z, 0) := by
  simpa using
    (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.closedImmersionNormalChart X Y i m d z).left_inv
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.closedImmersionNormalChart_mem_source X Y i m d z)

/-- 法空间的复维数为 `d - m`。 -/
theorem _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.closedImmersionNormalKernel_finrank :
    Module.finrank ℂ
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.closedImmersionDerivativeProjection X Y i m d z).ker =
        d - m := by
  have hdim :=
    ((_root_.OAI.Analysis.Foundations.SplitDerivativeNormalChart.ContinuousLinearMap.splitKernelEquiv (fderiv ℂ (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.inclusionInComplexCharts X Y i m d z)
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.localChart Y m z z)))
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.closedImmersionDerivativeProjection X Y i m d z)
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.closedImmersionDerivativeProjection_leftInverse X Y i m d z)).toLinearEquiv.finrank_eq
  simp only [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin] at hdim
  omega

/-- 在环境空间中选定的点附近，一点属于整个像集当且仅当
其法向坐标为零。正向推理利用诱导拓扑，
排除内蕴参数落在坐标邻域以外的像点。 -/
theorem eventually_mem_range_iff_normal_eq_zero :
    ∀ᶠ y in 𝓝 (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map i z),
      y ∈ Set.range (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map i) ↔
        ((_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.closedImmersionNormalChart X Y i m d z).symm
          (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.localChart X d (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map i z) y)).2 = 0 := by
  let eY := _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.localChart Y m z
  let eX := _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.localChart X d (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map i z)
  let eN := _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.closedImmersionNormalChart X Y i m d z
  let g := _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map i
  have hzY : z ∈ eY.source := _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.mem_localChart_source Y m z
  have hzX : g z ∈ eX.source := _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.mem_localChart_source X d (g z)
  have hzN : (eY z, 0) ∈ eN.source :=
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.closedImmersionNormalChart_mem_source X Y i m d z
  have hzNt : eX (g z) ∈ eN.target :=
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.closedImmersionNormalChart_mem_target X Y i m d z
  have hcenter : eN.symm (eX (g z)) = (eY z, 0) :=
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.closedImmersionNormalChart_symm_center X Y i m d z
  have hparam : ∀ᶠ w in 𝓝 z, w ∈ eY.source ∧ (eY w, 0) ∈ eN.source := by
    filter_upwards [eY.open_source.mem_nhds hzY,
      ((eY.continuousAt hzY).prodMk continuousAt_const)
        (eN.open_source.mem_nhds hzN)] with w hwY hwN
    exact ⟨hwY, hwN⟩
  rw [(_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.isInducing_map_of_closedImmersion i).nhds_eq_comap z, eventually_comap] at hparam
  have hN : ∀ᶠ y in 𝓝 (g z), eX y ∈ eN.target :=
    (eX.continuousAt hzX) (eN.open_target.mem_nhds hzNt)
  have hc : ContinuousAt (fun y => (eN.symm (eX y)).1) (g z) :=
    ((eN.continuousAt_symm hzNt).comp (eX.continuousAt hzX)).fst
  have hback : ∀ᶠ y in 𝓝 (g z),
      g (eY.symm (eN.symm (eX y)).1) ∈ eX.source := by
    have hcont : ContinuousAt (fun y => g (eY.symm (eN.symm (eX y)).1)) (g z) := by
      apply (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.continuous_map i).continuousAt.comp
      apply ContinuousAt.comp _ hc
      change ContinuousAt eY.symm (eN.symm (eX (g z))).1
      rw [hcenter]
      exact eY.continuousAt_symm (eY.map_source hzY)
    apply hcont (eX.open_source.mem_nhds _)
    change g (eY.symm (eN.symm (eX (g z))).1) ∈ eX.source
    rw [hcenter, eY.left_inv hzY]
    exact hzX
  filter_upwards [hparam, hN, hback, eX.open_source.mem_nhds hzX] with y hpre hyN hyback hyX
  constructor
  · rintro ⟨w, rfl⟩
    obtain ⟨hwY, hwN⟩ := hpre w rfl
    have hφ : eN (eY w, 0) = eX (g w) := by
      change eX (g (eY.symm (eY w))) + 0 = _
      rw [eY.left_inv hwY, add_zero]
    have heq := eN.left_inv hwN
    rw [hφ] at heq
    exact congrArg Prod.snd heq
  · intro hn
    change (eN.symm (eX y)).2 = 0 at hn
    refine ⟨eY.symm (eN.symm (eX y)).1, ?_⟩
    apply eX.injOn hyback hyX
    have hright := eN.right_inv hyN
    change eX (g (eY.symm (eN.symm (eX y)).1)) + (eN.symm (eX y)).2 = eX y at hright
    rw [hn] at hright
    simpa only [Submodule.coe_zero, add_zero] using hright

/-- 由邻域命题提取出环境空间中的一个开邻域，在其上可用法向坐标
刻画闭浸入的整个像。 -/
theorem _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.exists_open_normalCriterion :
    ∃ W : Set (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X), IsOpen W ∧ _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map i z ∈ W ∧
      ∀ y ∈ W, y ∈ Set.range (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map i) ↔
        ((_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.closedImmersionNormalChart X Y i m d z).symm
          (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.localChart X d (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map i z) y)).2 = 0 := by
  obtain ⟨W, hWsub, hWopen, hzW⟩ := mem_nhds_iff.mp
    (eventually_mem_range_iff_normal_eq_zero X Y i m d z)
  exact ⟨W, hWopen, hzW, hWsub⟩

/-- 设 `i : Y → X` 为 `ℂ` 上两个光滑概形之间的闭浸入，二者的维数分别为 `m`
和 `d`，且 `z ∈ Y(ℂ)`。这个坐标图将 `i(z)` 在 `X(ℂ)` 中的一个邻域映到 `ℂ^m × ker
P`，其中 `P` 是为 `i` 的坐标导数选定的左逆。在坐标图的整个
定义域内，一点属于 `i(Y(ℂ))` 当且仅当其第二坐标为零。 -/
def _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.closedImmersionFlatteningChart :
    OpenPartialHomeomorph (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X)
      ((Fin m → ℂ) ×
        (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.closedImmersionDerivativeProjection X Y i m d z).ker) :=
  ((_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.localChart X d (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map i z)).trans
    (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.closedImmersionNormalChart X Y i m d z).symm).restrOpen
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.exists_open_normalCriterion X Y i m d z).choose
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.exists_open_normalCriterion X Y i m d z).choose_spec.1

@[simp] theorem _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.closedImmersionFlatteningChart_apply (y : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X) :
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.closedImmersionFlatteningChart X Y i m d z y =
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.closedImmersionNormalChart X Y i m d z).symm
        (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.localChart X d (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map i z) y) := rfl

@[simp] theorem _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.closedImmersionFlatteningChart_center :
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.closedImmersionFlatteningChart X Y i m d z (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map i z) =
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.localChart Y m z z, 0) :=
  _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.closedImmersionNormalChart_symm_center X Y i m d z

/-- 设 `i : Y → X` 为 `ℂ` 上两个光滑概形之间的闭浸入，二者的维数分别为 `m`
和 `d`，且 `z ∈ Y(ℂ)`。设 `P : ℂ^d → ℂ^m` 是为
`i` 在解析坐标下的导数选定的左逆。由于 `ker P` 的复维数为 `d-m`，这里可以选取
连续复线性等价 `ker P ≃ ℂ^{d-m}`。 -/
def _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.closedImmersionNormalKernelEquiv :
    (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.closedImmersionDerivativeProjection X Y i m d z).ker ≃L[ℂ]
      (Fin (d - m) → ℂ) :=
  (LinearEquiv.ofFinrankEq _ _ (by
    simpa only [Module.finrank_pi, Fintype.card_fin] using
      _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.closedImmersionNormalKernel_finrank X Y i m d z)).toContinuousLinearEquiv

/-- 设 `i : Y → X` 为 `ℂ` 上两个光滑概形之间的闭浸入，二者的维数分别为 `m`
和 `d`，且 `z ∈ Y(ℂ)`。这个坐标图将 `i(z)` 在 `X(ℂ)` 中的一个邻域映到 `ℂ^m ×
ℂ^{d-m}`。其第二坐标是相对于 `Y` 的法向坐标，在整个定义域中，该坐标的零点集
恰为 `Y(ℂ)` 的像与该定义域的交。 -/
def _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.closedImmersionStandardFlatteningChart :
    OpenPartialHomeomorph (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X)
      ((Fin m → ℂ) × (Fin (d - m) → ℂ)) :=
  (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.closedImmersionFlatteningChart X Y i m d z).trans
    (((ContinuousLinearEquiv.refl ℂ (Fin m → ℂ)).prodCongr
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.closedImmersionNormalKernelEquiv X Y i m d z)).toHomeomorph.toOpenPartialHomeomorph)

@[simp] theorem _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.closedImmersionStandardFlatteningChart_apply (y : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X) :
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.closedImmersionStandardFlatteningChart X Y i m d z y =
      ((_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.closedImmersionFlatteningChart X Y i m d z y).1,
        _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.closedImmersionNormalKernelEquiv X Y i m d z
          (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.closedImmersionFlatteningChart X Y i m d z y).2) := rfl

@[simp] theorem _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.closedImmersionStandardFlatteningChart_source :
    (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.closedImmersionStandardFlatteningChart X Y i m d z).source =
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.closedImmersionFlatteningChart X Y i m d z).source := by
  simp only [_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.closedImmersionStandardFlatteningChart, OpenPartialHomeomorph.trans_source,
    Homeomorph.toOpenPartialHomeomorph_source, Set.preimage_univ, Set.inter_univ]

@[simp] theorem _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.closedImmersionStandardFlatteningChart_center :
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.closedImmersionStandardFlatteningChart X Y i m d z
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map i z) = (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.localChart Y m z z, 0) := by simp

end ComplexPoint
end

end

end OAI.AlgebraicGeometry.ClosedImmersion.NormalCoordinates
