/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.AnalyticMap
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

namespace OAI.AlgebraicGeometry.ClosedImmersion.AnalyticLeftInverse

open _root_.AlgebraicGeometry

/-!
# 由截面提升得到解析局部左逆

在环境空间中可取同一个仿射邻域，使内蕴的正则坐标函数都能沿闭浸入提升。
对这些函数作解析求值，可为用复坐标图表示的包含映射构造局部左逆，
特别地，该包含映射的导数是单射。
-/

noncomputable section

open _root_.CategoryTheory _root_.Topology _root_.TopologicalSpace Filter

section
namespace ComplexPoint

variable (X Y : Over (Spec ↧ℂ))
  (i : Y ⟶ X) (m d : ℕ)
  [SmoothOfRelativeDimension m Y.hom] [SmoothOfRelativeDimension d X.hom]

/-- 设 `i : Y → X` 为两个光滑复概形之间的态射，二者的维数分别为 `m` 和 `d`，
且 `z ∈ Y(ℂ)`。若 `eY` 和 `eX` 分别为在 `z` 和 `i(z)` 处选取的解析坐标图，则这里给出
坐标表达式 `eX ∘ i ∘ eY⁻¹ : ℂ^m → ℂ^d`，它在两个坐标图都有定义的地方成立。 -/
def _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.inclusionInComplexCharts (z : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint Y) :
    (Fin m → ℂ) → (Fin d → ℂ) :=
  fun v => _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.localChart X d (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map i z)
    (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map i ((_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.localChart Y m z).symm v))

end ComplexPoint
end

end

end OAI.AlgebraicGeometry.ClosedImmersion.AnalyticLeftInverse
