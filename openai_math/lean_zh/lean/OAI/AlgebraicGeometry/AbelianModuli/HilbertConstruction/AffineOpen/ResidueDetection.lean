import Mathlib.AlgebraicGeometry.ResidueField
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 通过剩余域检测 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.AffineOpen.ResidueDetection

noncomputable section

/-! 仿射概形的一个开子集等于整个概形，当且仅当每个剩余域值点都经由该开子集分解。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

theorem affineResiduePoint_image (R : CommRingCat.{u}) (p : PrimeSpectrum R) :
    (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField)))
      (⊥ : PrimeSpectrum p.asIdeal.ResidueField) = p := by
  apply PrimeSpectrum.ext
  change RingHom.ker (algebraMap R p.asIdeal.ResidueField) = p.asIdeal
  exact p.asIdeal.ker_algebraMap_residueField

theorem affineOpen_eq_top_iff_residuePoints (R : CommRingCat.{u}) (U : (Spec R).Opens) :
    U = ⊤ ↔ ∀ p : PrimeSpectrum R,
      (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))) ⁻¹ᵁ U = ⊤ := by
  constructor
  · intro h p
    rw [h, Scheme.Hom.preimage_top]
  · intro h
    apply top_unique
    intro p _
    change PrimeSpectrum R at p
    have hp : (⊥ : PrimeSpectrum p.asIdeal.ResidueField) ∈
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))) ⁻¹ᵁ U := by
      rw [h p]
      trivial
    change (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField)))
      (⊥ : PrimeSpectrum p.asIdeal.ResidueField) ∈ U at hp
    rwa [affineResiduePoint_image] at hp

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.AffineOpen.ResidueDetection
