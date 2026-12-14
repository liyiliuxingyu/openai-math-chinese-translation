import Mathlib.AlgebraicGeometry.Pullbacks
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 积的投影 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.ProductProjections

noncomputable section

/-! 对于以张量积描述的纤维积，给出到该纤维积的仿射态射的投影公式。 -/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
open scoped TensorProduct

universe u

variable (R A B C : Type u) [CommRing R] [CommRing A] [CommRing B] [CommRing C]
  [Algebra R A] [Algebra R B] [Algebra R C] (φ : A ⊗[R] B →ₐ[R] C)

theorem affineProductComparison_fst :
    (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ (pullbackSpecIso R A B).inv) ≫
      pullback.fst _ _ = Spec.map (CommRingCat.ofHom (φ.comp (Algebra.TensorProduct.includeLeft (S := R))).toRingHom) := by
  rw [Category.assoc, pullbackSpecIso_inv_fst, ← Spec.map_comp]
  rfl

theorem affineProductComparison_snd :
    (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ (pullbackSpecIso R A B).inv) ≫
      pullback.snd _ _ = Spec.map (CommRingCat.ofHom (φ.comp Algebra.TensorProduct.includeRight).toRingHom) := by
  rw [Category.assoc, pullbackSpecIso_inv_snd, ← Spec.map_comp]
  rfl

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.ProductProjections
