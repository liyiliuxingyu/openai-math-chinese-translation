import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Constant.CharacterSectionProjectors
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 特征标层的截面 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Constant.CharacterSheafSections

noncomputable section

/-! 在驯的情形下，对常挠子的每个实际特征标层和底的每个开集，都构造出一个秩一自由截面模。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {S : Scheme.{u}} (c : K →+* Γ(S, ⊤))
    (G : Type u) [CommGroup G] [Fintype G]

def constantCharacterSheaf (χ : G →* Kˣ) : S.Modules :=
  IdempotentSheafSummands.idempotentSheafSummand
    (Sheaf.CharacterAverages.sheafCharacterAverage c (StructureRepresentation.constantStructurePushforward S G) (StructureRepresentation.constantStructureRepresentation S G) χ)

def constantCharacterSheafSectionsEquiv [HasEnoughRootsOfUnity K (Monoid.exponent G)]
    (χ : G →* Kˣ) (hG : (Fintype.card G : K) ≠ 0) (U : S.Opens) :
    Γ(constantCharacterSheaf c G χ, U) ≃ₗ[Γ(S, U)] Γ(S, U) :=
  IdempotentSheafSectionRanges.idempotentSheafSectionRangeEquiv _ (Sheaf.CharacterAverages.sheafCharacterAverage_idempotent c _ _ χ hG) U ≪≫ₗ
    LinearEquiv.ofEq _ _ (congrArg LinearMap.range (CharacterSectionProjectors.constantCharacterSectionProjector_eq c G U χ hG)) ≪≫ₗ
      Linear.ConjugateRanges.linearConjugateRangeEquiv (StructureSectionEquivalence.constantStructureSectionEquiv S G U) (CharacterSectionProjectors.openRegularCharacterProjector c G U χ) ≪≫ₗ
        CharacterSectionProjectors.openRegularCharacterProjectorRangeEquiv c G U χ

theorem constantCharacterSheafSections_finite_free [HasEnoughRootsOfUnity K (Monoid.exponent G)]
    (χ : G →* Kˣ) (hG : (Fintype.card G : K) ≠ 0) (U : S.Opens) :
    Module.Finite Γ(S, U) Γ(constantCharacterSheaf c G χ, U) ∧
      Module.Free Γ(S, U) Γ(constantCharacterSheaf c G χ, U) :=
  ⟨Module.Finite.equiv (constantCharacterSheafSectionsEquiv c G χ hG U).symm,
    Module.Free.of_equiv (constantCharacterSheafSectionsEquiv c G χ hG U).symm⟩

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Constant.CharacterSheafSections
