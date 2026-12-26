import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Quotient.Charts
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 坐标图转移 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Quotient

noncomputable section

/-! 商模坐标图之间的显式坐标变换。 -/

universe u v w

variable {R : Type u} [Ring R] {U : Type v} {V : Type w}
  [AddCommGroup U] [AddCommGroup V] [Module R U] [Module R V]

/-- 用已有的标架将商映射归一化。 -/
def Charts.QuotientChart.projection (c : Charts.QuotientChart R U V) : U × V →ₗ[R] U :=
  LinearMap.id.coprod c.coordinates

/-- 环境空间坐标变换的第一分块。 -/
def Charts.QuotientChart.firstBlock (c : Charts.QuotientChart R U V) (e : U × V →ₗ[R] U × V) : U →ₗ[R] U :=
  (c.projection.comp e).comp (LinearMap.inl R U V)

/-- 环境空间坐标变换的第二分块。 -/
def Charts.QuotientChart.secondBlock (c : Charts.QuotientChart R U V) (e : U × V →ₗ[R] U × V) : V →ₗ[R] U :=
  (c.projection.comp e).comp (LinearMap.inr R U V)

/-- 在第一分块可逆的重叠部分上，新坐标为 `A⁻¹B`。 -/
def Charts.QuotientChart.transitionCoordinates (c : Charts.QuotientChart R U V) (e : U × V →ₗ[R] U × V)
    (h : Function.Bijective (c.firstBlock e)) : V →ₗ[R] U :=
  (LinearEquiv.ofBijective (c.firstBlock e) h).symm.toLinearMap.comp (c.secondBlock e)

/-- 用新投影的第一分块重新归一化该投影，恢复原商映射。 -/
theorem Charts.QuotientChart.transition_projection (c : Charts.QuotientChart R U V) (e : U × V →ₗ[R] U × V)
    (h : Function.Bijective (c.firstBlock e)) :
    (LinearEquiv.ofBijective (c.firstBlock e) h).toLinearMap.comp
      (LinearMap.id.coprod (c.transitionCoordinates e h)) = c.projection.comp e := by
  let A := LinearEquiv.ofBijective (c.firstBlock e) h
  apply LinearMap.ext
  rintro ⟨u, v⟩
  change A (u + A.symm (c.secondBlock e v)) = (c.projection.comp e) (u, v)
  rw [map_add, A.apply_symm_apply]
  change (c.projection.comp e) (u, 0) + (c.projection.comp e) (0, v) =
    (c.projection.comp e) (u, v)
  rw [← map_add]
  congr 1
  simp

/-- 新坐标下定义该商的子模恰为原定义子模的逆像。 -/
theorem Charts.QuotientChart.transition_kernel (c : Charts.QuotientChart R U V) (e : U × V →ₗ[R] U × V)
    (h : Function.Bijective (c.firstBlock e)) :
    (Charts.QuotientChart.ofCoordinates (c.transitionCoordinates e h)).val = c.val.comap e := by
  change (LinearMap.id.coprod (c.transitionCoordinates e h)).ker = c.val.comap e
  have hk := congrArg LinearMap.ker (c.transition_projection e h)
  rw [LinearEquiv.ker_comp] at hk
  exact hk.trans (congrArg (fun N => N.comap e) c.kernel_eq.symm)

/-- 新环境坐标下实际的商坐标图中的点。 -/
def Charts.QuotientChart.transition (c : Charts.QuotientChart R U V) (e : U × V →ₗ[R] U × V)
    (h : Function.Bijective (c.firstBlock e)) : Charts.QuotientChart R U V :=
  Charts.QuotientChart.ofCoordinates (c.transitionCoordinates e h)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Quotient
