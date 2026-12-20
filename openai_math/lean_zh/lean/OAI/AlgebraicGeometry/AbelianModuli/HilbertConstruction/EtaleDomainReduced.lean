import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Localization.FractionRing
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 整环上平展代数的既约性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.EtaleDomainReduced

noncomputable section

/-! 将整环上的平坦、非分歧的本质有限型代数嵌入其泛纤维，可知该代数既约。 -/

open scoped TensorProduct

universe u v

theorem flat_unramified_domain_isReduced (R : Type u) (S : Type v)
    [CommRing R] [IsDomain R] [CommRing S] [Algebra R S]
    [Module.Flat R S] [Algebra.FormallyUnramified R S] [Algebra.EssFiniteType R S] : IsReduced S := by
  let K := FractionRing R
  let f := Algebra.TensorProduct.includeRight (R := R) (A := K) (B := S)
  have hf : Function.Injective f := by
    have h : ⇑f = (LinearMap.rTensor S (Algebra.ofId R K).toLinearMap).comp
        (Algebra.TensorProduct.lid R S).symm.toLinearMap := by
      ext x
      simp [f]
    rw [h]
    have hi : Function.Injective (LinearMap.rTensor S (Algebra.ofId R K).toLinearMap) :=
      Module.Flat.rTensor_preserves_injective_linearMap (Algebra.ofId R K).toLinearMap
        (IsFractionRing.injective R K)
    exact hi.comp (Algebra.TensorProduct.lid R S).symm.injective
  have : IsReduced (K ⊗[R] S) := Algebra.FormallyUnramified.isReduced_of_field K _
  exact isReduced_of_injective f hf

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.EtaleDomainReduced
