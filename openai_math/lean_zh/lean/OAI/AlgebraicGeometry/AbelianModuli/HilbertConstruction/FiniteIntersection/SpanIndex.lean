import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.FiniteIntersection.Unions
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 具有共同目标的箭头对的指标 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.FiniteIntersection.SpanIndex

noncomputable section

/-! 一个有限指标类型记录交图式中所有具有共同目标的包含映射对。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {R : Type u} [CommRing R] (X : Over (Spec (.of R))) [CompactSpace X.left]

abbrev finiteIntersectionSpanIndex :=
  {p : HilbertConstruction.Finite.AffineIntersections.finiteIntersectionIndex X × HilbertConstruction.Finite.AffineIntersections.finiteIntersectionIndex X × HilbertConstruction.Finite.AffineIntersections.finiteIntersectionIndex X //
    p.1.val ⊆ p.2.1.val ∧ p.1.val ⊆ p.2.2.val}

instance finiteIntersectionSpanIndex_finite : Finite (finiteIntersectionSpanIndex X) := inferInstance

abbrev finiteIntersectionSpanBase (j : finiteIntersectionSpanIndex X) : HilbertConstruction.Finite.AffineIntersections.finiteIntersectionIndex X :=
  j.val.1

abbrev finiteIntersectionSpanLeft (j : finiteIntersectionSpanIndex X) : HilbertConstruction.Finite.AffineIntersections.finiteIntersectionIndex X :=
  j.val.2.1

abbrev finiteIntersectionSpanRight (j : finiteIntersectionSpanIndex X) : HilbertConstruction.Finite.AffineIntersections.finiteIntersectionIndex X :=
  j.val.2.2

abbrev finiteIntersectionSpanUnion (j : finiteIntersectionSpanIndex X) : HilbertConstruction.Finite.AffineIntersections.finiteIntersectionIndex X :=
  Unions.finiteIntersectionUnion X (finiteIntersectionSpanLeft X j) (finiteIntersectionSpanRight X j)

theorem finiteIntersectionSpan_left (j : finiteIntersectionSpanIndex X) :
    (finiteIntersectionSpanBase X j).val ⊆ (finiteIntersectionSpanLeft X j).val := j.property.1

theorem finiteIntersectionSpan_right (j : finiteIntersectionSpanIndex X) :
    (finiteIntersectionSpanBase X j).val ⊆ (finiteIntersectionSpanRight X j).val := j.property.2

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.FiniteIntersection.SpanIndex
