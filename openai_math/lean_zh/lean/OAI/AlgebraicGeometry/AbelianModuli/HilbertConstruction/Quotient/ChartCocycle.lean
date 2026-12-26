import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Quotient.ChartTransitions
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 坐标图的余循环 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Quotient

noncomputable section

/-! 实际的商坐标图转移关于恒等映射和复合的相容性。 -/

universe u v w

variable {R : Type u} [Ring R] {U : Type v} {V : Type w}
  [AddCommGroup U] [AddCommGroup V] [Module R U] [Module R V]

/-- 新的商投影由显式归一化的分块公式给出。 -/
theorem Charts.QuotientChart.transition_projection_comp (c : Charts.QuotientChart R U V) (e : U × V →ₗ[R] U × V)
    (h : Function.Bijective (c.firstBlock e)) :
    (c.firstBlock e).comp (c.transition e h).projection = c.projection.comp e := by
  change (c.firstBlock e).comp
    (LinearMap.id.coprod (Charts.QuotientChart.ofCoordinates (c.transitionCoordinates e h)).coordinates) = _
  rw [Charts.QuotientChart.coordinates_ofCoordinates]
  exact c.transition_projection e h

/-- 复合两个有效坐标变换时，第一分块相乘。 -/
theorem Charts.QuotientChart.firstBlock_comp (c : Charts.QuotientChart R U V) (e f : U × V →ₗ[R] U × V)
    (h : Function.Bijective (c.firstBlock e)) :
    c.firstBlock (e.comp f) = (c.firstBlock e).comp ((c.transition e h).firstBlock f) := by
  have he := congrArg
    (fun q : U × V →ₗ[R] U => (q.comp f).comp (LinearMap.inl R U V))
    (c.transition_projection_comp e h)
  exact he.symm

/-- 相继施行两个有效坐标变换，得到的复合变换仍然有效。 -/
theorem Charts.QuotientChart.firstBlock_comp_bijective (c : Charts.QuotientChart R U V) (e f : U × V →ₗ[R] U × V)
    (he : Function.Bijective (c.firstBlock e))
    (hf : Function.Bijective ((c.transition e he).firstBlock f)) :
    Function.Bijective (c.firstBlock (e.comp f)) := by
  rw [c.firstBlock_comp e f he]
  exact he.comp hf

/-- 就实际定义商的子模而言，坐标变换满足余循环恒等式。 -/
theorem Charts.QuotientChart.transition_comp (c : Charts.QuotientChart R U V) (e f : U × V →ₗ[R] U × V)
    (he : Function.Bijective (c.firstBlock e))
    (hf : Function.Bijective ((c.transition e he).firstBlock f)) :
    (c.transition e he).transition f hf =
      c.transition (e.comp f) (c.firstBlock_comp_bijective e f he hf) := by
  apply Subtype.ext
  change (Charts.QuotientChart.ofCoordinates ((c.transition e he).transitionCoordinates f hf)).val =
    (Charts.QuotientChart.ofCoordinates (c.transitionCoordinates (e.comp f) _)).val
  rw [Charts.QuotientChart.transition_kernel, Charts.QuotientChart.transition_kernel]
  change (Charts.QuotientChart.ofCoordinates (c.transitionCoordinates e he)).val.comap f = c.val.comap (e.comp f)
  rw [Charts.QuotientChart.transition_kernel]
  rfl

/-- 环境空间的恒等映射总给出有效的第一分块。 -/
theorem Charts.QuotientChart.firstBlock_id (c : Charts.QuotientChart R U V) : c.firstBlock LinearMap.id = LinearMap.id := by
  simp [Charts.QuotientChart.firstBlock, Charts.QuotientChart.projection]

/-- 恒等坐标变换恢复原商。 -/
theorem Charts.QuotientChart.transition_id (c : Charts.QuotientChart R U V) :
    c.transition LinearMap.id (by rw [c.firstBlock_id]; exact Function.bijective_id) = c := by
  apply Subtype.ext
  exact c.transition_kernel LinearMap.id _

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Quotient
