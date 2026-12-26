import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.SourcePropertyOpenRecovery
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 性质成立的开集的最大性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Proper.PropertyOpenMaximality

noncomputable section

/-! 若在目标端复合开浸入保持所考察的性质，则在固有情形下，基底上由该性质确定的开集是使限制后的族具有这一性质的最大开集。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtSource P]
variable [P.IsStableUnderBaseChange] [P.RespectsRight (@IsOpenImmersion : MorphismProperty Scheme.{u})]
variable {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f]

theorem properSourcePropertyBaseOpen_restrict_iff (U : S.Opens) :
    P (f ∣_ U) ↔ U ≤ SourcePropertyBaseOpen.properSourcePropertyBaseOpen P f := by
  constructor
  · intro hP
    have hp : P ((f ∣_ U) ≫ U.ι) :=
      MorphismProperty.RespectsRight.postcomp (Q := @IsOpenImmersion) U.ι inferInstance _ hP
    rw [morphismRestrict_ι] at hp
    have hsrc := (SourcePropertyOpenLocus.sourcePropertyOpenLocus_iff P f (f ⁻¹ᵁ U)).mp hp
    intro s hs hbad
    obtain ⟨x, hx, hxs⟩ := hbad
    apply hx
    apply hsrc
    change f x ∈ U
    rwa [hxs]
  · intro hU
    apply SourcePropertyOpenRecovery.property_recovery_of_range_subset_open P _ _ f U.ι
      (isPullback_morphismRestrict f U).flip (SourcePropertyBaseOpen.properSourcePropertyBaseOpen P f)
      (SourcePropertyBaseOpen.properSourcePropertyBaseOpen_restrict P f)
    rintro s ⟨s', rfl⟩
    exact hU s'.property

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Proper.PropertyOpenMaximality
