import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Isomorphisms
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 坐标图 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Quotient.Charts

noncomputable section

/-! 格拉斯曼参数空间中所用商模坐标图的显式坐标。 -/

universe u v w

variable (R : Type u) [Ring R] (U : Type v) (V : Type w)
  [AddCommGroup U] [AddCommGroup V] [Module R U] [Module R V]

/-- 当第一直和项同构地映到一个商上时，这个商就落在此坐标图中。 -/
def QuotientChart :=
  {N : Submodule R (U × V) // Function.Bijective (N.mkQ.comp (LinearMap.inl R U V))}

namespace QuotientChart

variable {R U V}

/-- 第一直和项给出坐标图中一个商的典范标架。 -/
def frame (c : QuotientChart R U V) : U ≃ₗ[R] ((U × V) ⧸ c.val) :=
  LinearEquiv.ofBijective (c.val.mkQ.comp (LinearMap.inl R U V)) c.property

@[simp]
theorem frame_apply (c : QuotientChart R U V) (u : U) :
    c.frame u = c.val.mkQ (u, 0) := rfl

/-- 将第二直和项用第一直和项给出的标架表示。 -/
def coordinates (c : QuotientChart R U V) : V →ₗ[R] U :=
  c.frame.symm.toLinearMap.comp (c.val.mkQ.comp (LinearMap.inr R U V))

/-- 每个商类都是两个坐标分量之和。 -/
theorem frame_symm_mkQ (c : QuotientChart R U V) (u : U) (v : V) :
    c.frame.symm (c.val.mkQ (u, v)) = u + c.coordinates v := by
  have he : (u, v) = (u, (0 : V)) + ((0 : U), v) := by simp
  rw [he, map_add, map_add]
  change c.frame.symm (c.frame u) + c.coordinates v = _
  rw [c.frame.symm_apply_apply]

/-- 线性映射通过其分裂投影的核指定商坐标图中的一个点。 -/
def ofCoordinates (L : V →ₗ[R] U) : QuotientChart R U V := by
  let f : U × V →ₗ[R] U := LinearMap.id.coprod L
  have hf : Function.Surjective f := fun u => ⟨(u, 0), by simp [f]⟩
  let e := f.quotKerEquivOfSurjective hf
  have he (u : U) : e (f.ker.mkQ (u, 0)) = u := by simp [e, f]
  refine ⟨f.ker, ?_, ?_⟩
  · intro u v huv
    exact (he u).symm.trans ((congrArg e huv).trans (he v))
  · intro q
    refine ⟨e q, e.injective ?_⟩
    exact he (e q)

/-- 坐标图中商映射的核由其坐标映射确定。 -/
theorem kernel_eq (c : QuotientChart R U V) :
    c.val = (LinearMap.id.coprod c.coordinates).ker := by
  ext x
  change x ∈ c.val ↔ x.1 + c.coordinates x.2 = 0
  rw [← Submodule.Quotient.mk_eq_zero]
  exact (c.frame.symm.map_eq_zero_iff).symm.trans
    (Iff.of_eq (congrArg (fun u : U => u = 0) (c.frame_symm_mkQ x.1 x.2)))

/-- 从坐标重构商，可恢复原来的子模。 -/
theorem ofCoordinates_coordinates (c : QuotientChart R U V) :
    ofCoordinates c.coordinates = c := by
  apply Subtype.ext
  exact c.kernel_eq.symm

/-- 分裂投影的核所对应的坐标就是给定的线性映射。 -/
theorem coordinates_ofCoordinates (L : V →ₗ[R] U) :
    (ofCoordinates L).coordinates = L := by
  ext v
  let c := ofCoordinates L
  apply c.frame.injective
  change c.frame (c.frame.symm (c.val.mkQ (0, v))) = c.frame (L v)
  rw [c.frame.apply_symm_apply, frame_apply]
  apply (LinearMap.quotKerEquivOfSurjective
    (LinearMap.id.coprod L) (fun u => ⟨(u, 0), by simp⟩)).injective
  change (LinearMap.id.coprod L) (0, v) = (LinearMap.id.coprod L) (L v, 0)
  simp

/-- 固定坐标图中的商恰由两个直和项之间的线性映射参数化。 -/
def coordinateEquiv : QuotientChart R U V ≃ (V →ₗ[R] U) where
  toFun := QuotientChart.coordinates
  invFun := ofCoordinates
  left_inv := ofCoordinates_coordinates
  right_inv := coordinates_ofCoordinates

end QuotientChart

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Quotient.Charts
