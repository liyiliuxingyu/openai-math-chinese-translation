import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.ImmersionTransport
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 模型之间的共轭 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.ModelConjugation

noncomputable section

/-! 通过恢复同构，可将实际的仿射映射转移为张量模型之间的映射。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {R A B X Y : Type u}
variable [CommRing R] [CommRing A] [CommRing B] [CommRing X] [CommRing Y]
variable [Algebra R A] [Algebra R B] [Algebra R X] [Algebra R Y]

def modelConjugateMap (eA : A ≃ₐ[R] X) (eB : B ≃ₐ[R] Y) (φ : A →ₐ[R] B) : X →ₐ[R] Y :=
  eB.toAlgHom.comp (φ.comp eA.symm.toAlgHom)

theorem modelConjugateMap_recovery (eA : A ≃ₐ[R] X) (eB : B ≃ₐ[R] Y) (φ : A →ₐ[R] B) (a : A) :
    modelConjugateMap eA eB φ (eA a) = eB (φ a) := by
  change eB (φ (eA.symm (eA a))) = eB (φ a)
  rw [eA.symm_apply_apply]

theorem modelConjugateMap_isOpenImmersion
    (eA : A ≃ₐ[R] X) (eB : B ≃ₐ[R] Y) (φ : A →ₐ[R] B)
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom φ.toRingHom))] :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (modelConjugateMap eA eB φ).toRingHom)) :=
  ImmersionTransport.isOpenImmersion_SpecMap_of_conjugate φ.toRingHom (modelConjugateMap eA eB φ).toRingHom
    eA.toRingEquiv eB.toRingEquiv (fun a => (modelConjugateMap_recovery eA eB φ a).symm)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.ModelConjugation
