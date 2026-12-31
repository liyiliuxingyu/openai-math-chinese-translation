import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Algebra.Basic
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 作用的输运 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Dual.ActionTransport

noncomputable section

/-! 沿坐标图及其余法对偶比较输运一个作用时，
指定的生成元算子保持不变。 -/

variable {R k U V W O I : Type} [CommRing R] [CommRing k] [Algebra R k]
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module R W] [CommRing O]
  (t : U ≃ₗ[k] V) (e : U ≃ₗ[k] (W →ₗ[R] k)) (ρ : O →+* Module.End k V)

def transportedDualAction : O →+* Module.End k (W →ₗ[R] k) :=
  (t.symm.trans e).conjRingEquiv.toRingHom.comp ρ

theorem transportedDualAction_apply (a : O) (ℓ : W →ₗ[R] k) :
    transportedDualAction t e ρ a ℓ = e (t.symm (ρ a (t (e.symm ℓ)))) := rfl

theorem transportedDualAction_generator (a : I → O) (d : I → Module.End k U)
    (c : I → Module.End R W)
    (ht : ∀ i u, ρ (a i) (t u) = t (d i u))
    (he : ∀ i u, e (d i u) = (e u).comp (c i))
    (i : I) (ℓ : W →ₗ[R] k) :
    transportedDualAction t e ρ (a i) ℓ = ℓ.comp (c i) := by
  rw [transportedDualAction_apply, ht, t.symm_apply_apply, he, e.apply_symm_apply]

end

end OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Dual.ActionTransport
