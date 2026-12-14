import OAI.AlgebraicGeometry.HilbertScheme.Presentations.Affine.ProjectiveAmbientNaturality
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 基概形上的态射归纳法 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.OverHomInduction

noncomputable section

/-! 固定基概形上的仿射测试概形之间的每个态射
都由其实际的系数同态诱导。
这个消去原理保留了依赖于源的结构态射和 Over 范畴中的态射。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
open OAI.AlgebraicGeometry.HilbertScheme.Presentations.Affine.ProjectiveAmbientNaturality.GradedHilbert
universe u

theorem affineOverHom_ring_induction {S : Scheme.{u}} {R A : Type u} [CommRing R] [CommRing A]
    (f : Spec (.of R) ⟶ S)
    (Q : ∀ (g : Spec (.of A) ⟶ S), (Over.mk g ⟶ Over.mk f) → Prop)
    (h : ∀ φ : R →+* A, Q (Spec.map (CommRingCat.ofHom φ) ≫ f) (HilbertScheme.Presentations.Affine.ProjectiveAmbientNaturality.GradedHilbert.affineTestMap f φ))
    (g : Spec (.of A) ⟶ S) (b : Over.mk g ⟶ Over.mk f) : Q g b := by
  rcases b with ⟨q, r, w⟩
  change Spec (.of A) ⟶ Spec (.of R) at q
  change q ≫ f = g at w
  cases w
  have he : (⟨q, r, rfl⟩ : Over.mk (q ≫ f) ⟶ Over.mk f) =
      Over.homMk q rfl := Over.OverMorphism.ext rfl
  rw [he]
  have ht := h (Spec.preimage q).hom
  change Q (Spec.map (Spec.preimage q) ≫ f) (Over.homMk (Spec.map (Spec.preimage q)) rfl) at ht
  exact (Spec.map_preimage q) ▸ ht

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.OverHomInduction
