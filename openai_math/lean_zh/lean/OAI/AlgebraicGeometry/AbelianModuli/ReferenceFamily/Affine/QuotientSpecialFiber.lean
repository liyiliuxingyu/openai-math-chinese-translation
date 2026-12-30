import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Tensor.ModelCartesian
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.Ideal.Over
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 取商与特殊纤维 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Affine.QuotientSpecialFiber

noncomputable section

/-! 对从基底扩张来的理想取商，就得到实际仿射概形的特殊纤维，
并保留取商所给出的具体嵌入。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped TensorProduct

theorem affine_quotient_specialFiber_isPullback
    (R S : Type) [CommRing R] [CommRing S] [Algebra R S] (I : Ideal R) :
    IsPullback
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map (algebraMap R S)))))
      (Spec.map (CommRingCat.ofHom (algebraMap (R ⧸ I) (S ⧸ I.map (algebraMap R S)))))
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) := by
  let e := Algebra.TensorProduct.quotIdealMapEquivQuotTensor S I
  have hm : e.symm.toRingHom.comp
      (Algebra.TensorProduct.includeRight : S →ₐ[R] (R ⧸ I) ⊗[R] S).toRingHom =
        Ideal.Quotient.mk (I.map (algebraMap R S)) := by
    apply RingHom.ext
    intro s
    apply e.injective
    change e (e.symm ((1 : R ⧸ I) ⊗ₜ[R] s)) = e (Ideal.Quotient.mk (I.map (algebraMap R S)) s)
    rw [e.apply_symm_apply, Algebra.TensorProduct.quotIdealMapEquivQuotTensor_mk]
  have hmap : HilbertConstruction.Tensor.ModelCartesian.tensorModelMap e =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map (algebraMap R S)))) := by
    change Spec.map (CommRingCat.ofHom _) = _
    rw [hm]
  have h := HilbertConstruction.Tensor.ModelCartesian.tensorModelMap_isPullback e
  rw [hmap] at h
  exact h

end

end OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Affine.QuotientSpecialFiber
