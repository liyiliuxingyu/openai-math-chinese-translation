/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import HodgeConjecture.Lemmas.AlgebraicGeometry.ClosedImmersion.NormalCoordinates
import HodgeConjecture.Lemmas.AlgebraicTopology.LocalHomology.HolomorphicNormalTransition

namespace OAI.AlgebraicGeometry.ClosedImmersion.HolomorphicCharts

open _root_.AlgebraicGeometry
open _root_.OpenPartialHomeomorph

/-!
# 将支集拉平的全纯坐标图

将法向坐标变换及其逆变换限制到二者均解析的相应开集，
就能从各中心处的解析性推出每个选定坐标图内处处的解析性。
所有坐标变换均来自前面构造的光滑概形之间的闭浸入。
-/

noncomputable section

open _root_.CategoryTheory _root_.Topology Filter

namespace OpenPartialHomeomorph

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace E] [CompleteSpace F]
  (e : OpenPartialHomeomorph E F)

/-- 设 `E` 和 `F` 为复 Banach 空间，`e` 为二者的开子集之间的同胚。
这里给出由定义域中满足下列条件的点 `x` 构成的开集，即 `e` 在 `x` 处复解析，
且其逆映射在 `e(x)` 处复解析。 -/
def biAnalyticLocus : Set E :=
  {x | AnalyticAt ℂ e x} ∩ (e.source ∩ e ⁻¹' {y | AnalyticAt ℂ e.symm y})

theorem biAnalyticLocus_isOpen : IsOpen (biAnalyticLocus e) :=
  (isOpen_analyticAt ℂ e).inter (e.isOpen_inter_preimage (isOpen_analyticAt ℂ e.symm))

/-- 设 `E` 和 `F` 为复 Banach 空间，`e` 为二者的开子集之间的同胚。将其
定义域限制到满足以下条件的点 `x`，即 `e` 在 `x` 处、`e⁻¹` 在 `e(x)` 处均复解析。
所得的开子集之间的同胚在两个方向上都解析。 -/
def biAnalyticRestrict : OpenPartialHomeomorph E F :=
  e.restrOpen (biAnalyticLocus e) (biAnalyticLocus_isOpen e)

end OpenPartialHomeomorph

section
namespace ComplexPoint

open _root_.OAI.AlgebraicTopology.Singular

variable (X Y : Over (Spec ↧ℂ))
  (i : Y ⟶ X) (m d : ℕ)
  [SmoothOfRelativeDimension m Y.hom] [SmoothOfRelativeDimension d X.hom]
  [IsClosedImmersion i.left] (z : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint Y)

/-- 设 `i : Y → X` 为 `ℂ` 上两个光滑概形之间的闭浸入，二者的维数分别为 `m`
和 `d`，且 `z ∈ Y(ℂ)`。设 `P` 是为
`i` 的坐标导数选定的左逆。连续复线性等价 `ℂ^m × ker P ≃ ℂ^m × ℂ^{d-m}` 保持第一坐标不变，
并在法空间 `ker P` 上使用选定的一组基。 -/
def _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.closedImmersionNormalCoordinatesLinearEquiv :
    ((Fin m → ℂ) ×
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.closedImmersionDerivativeProjection X Y i m d z).ker) ≃L[ℂ]
        ((Fin m → ℂ) × (Fin (d - m) → ℂ)) :=
  (ContinuousLinearEquiv.refl ℂ (Fin m → ℂ)).prodCongr
    (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.closedImmersionNormalKernelEquiv X Y i m d z)

/-- 设 `i : Y → X` 为维数分别为 `m,d` 的光滑复概形之间的闭浸入，且 `z
∈ Y(ℂ)`。在选定的解析坐标图中记 `g = e_X ∘ i ∘ e_Y⁻¹` 及 `a = e_Y(z)`。选取复线性映射
`P` 作为 `Dg(a)` 的左逆。这个从 `ℂ^d` 到 `ℂ^m ×
ℂ^{d-m}` 的局部同胚是 `(v,w) ↦ g(v)+w` 在 `(a,0)` 附近的局部逆，并利用选定的基将 `ker P` 与 `ℂ^{d-m}`
相等同。 -/
def _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.closedImmersionNormalCoordinateChange :
    OpenPartialHomeomorph (Fin d → ℂ) ((Fin m → ℂ) × (Fin (d - m) → ℂ)) :=
  (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.closedImmersionNormalChart X Y i m d z).symm.trans
    (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.closedImmersionNormalCoordinatesLinearEquiv X Y i m d z).toHomeomorph.toOpenPartialHomeomorph

/-- 设 `i : Y → X` 为 `ℂ` 上两个光滑概形之间的闭浸入，二者的维数分别为 `m`
和 `d`，且 `z ∈ Y(ℂ)`。这个坐标图将 `i(z)` 在 `X(ℂ)` 中的一个邻域映入 `ℂ^m ×
ℂ^{d-m}`，在其定义域内，`Y(ℂ)` 的像恰为法向坐标的零点集。
从环境空间的解析坐标图到此坐标图的坐标变换及其逆变换在各自的定义域内
处处全纯。 -/
def _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.closedImmersionHolomorphicFlatteningChart :
    OpenPartialHomeomorph (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X)
      ((Fin m → ℂ) × (Fin (d - m) → ℂ)) :=
  ((_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.localChart X d (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map i z)).trans
    (_root_.OAI.AlgebraicGeometry.ClosedImmersion.HolomorphicCharts.OpenPartialHomeomorph.biAnalyticRestrict (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.closedImmersionNormalCoordinateChange X Y i m d z))).restrOpen
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.closedImmersionStandardFlatteningChart X Y i m d z).source
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.closedImmersionStandardFlatteningChart X Y i m d z).open_source

end ComplexPoint
end

end

end OAI.AlgebraicGeometry.ClosedImmersion.HolomorphicCharts
