import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Smooth.SquareZeroMapIsomorphism
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 具有公共纤维的映射是同构 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.CommonFiberMapIsomorphism

noncomputable section

/-! 两个平方零形变若有同一条已作等同的纤维，则当目标
形式光滑时，它们之间的映射是同构。
保留给定的底层映射。 -/

variable {R P T B : Type*} [CommRing R] [CommRing P] [CommRing T] [CommRing B]
    [Algebra R P] [Algebra R T] [Algebra R B] [Algebra.FormallySmooth R T]
    (I : Ideal R) (hI : I * I = ⊥)
    (eP : (P ⧸ I.map (algebraMap R P)) ≃ₐ[R] B)
    (eT : (T ⧸ I.map (algebraMap R T)) ≃ₐ[R] B)
    (f : P →ₐ[R] T)
    (h : ∀ p : P, eT (Ideal.Quotient.mk (I.map (algebraMap R T)) (f p)) =
      eP (Ideal.Quotient.mk (I.map (algebraMap R P)) p))

include hI h in
theorem commonFiberMap_bijective : Function.Bijective f := by
  apply Smooth.SquareZeroMapIsomorphism.smooth_algebraHom_bijective_of_reduction_equiv I hI (eP.trans eT.symm) f
  apply AlgHom.ext
  intro p
  apply eT.injective
  change eT (Ideal.Quotient.mk (I.map (algebraMap R T)) (f p)) =
    eT (eT.symm (eP (Ideal.Quotient.mk (I.map (algebraMap R P)) p)))
  rw [eT.apply_symm_apply]
  exact h p

def commonFiberMapEquiv : P ≃ₐ[R] T :=
  AlgEquiv.ofBijective f (commonFiberMap_bijective I hI eP eT f h)

theorem commonFiberMapEquiv_toAlgHom : (commonFiberMapEquiv I hI eP eT f h).toAlgHom = f := rfl

end

end OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.CommonFiberMapIsomorphism
