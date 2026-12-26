import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Smooth.OpenSourceCriterion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 基底上的光滑开集 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Proper.SmoothBaseOpen

noncomputable section

/-! 去掉非光滑轨迹在固有态射下的像，就得到基底上的一个具体开集，整个族在其上光滑。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f] [LocallyOfFinitePresentation f]

def properSmoothBaseOpen : S.Opens :=
  ⟨(f '' (f.smoothLocus : Set X)ᶜ)ᶜ,
    (f.isClosedMap _ f.smoothLocus.isOpen.isClosed_compl).isOpen_compl⟩

theorem properSmoothBaseOpen_preimage : f ⁻¹ᵁ properSmoothBaseOpen f ≤ f.smoothLocus := by
  intro x hx
  by_contra h
  exact hx ⟨x, h, rfl⟩

theorem properSmoothBaseOpen_restrict_smooth : Smooth (f ∣_ properSmoothBaseOpen f) := by
  have hs : Smooth ((f ⁻¹ᵁ properSmoothBaseOpen f).ι ≫ f) :=
    HilbertConstruction.Smooth.OpenSourceCriterion.smooth_open_source_of_le_smoothLocus f _ (properSmoothBaseOpen_preimage f)
  have hc : Smooth ((f ∣_ properSmoothBaseOpen f) ≫ (properSmoothBaseOpen f).ι) := by
    rw [morphismRestrict_ι]
    exact hs
  have hpb : IsPullback (𝟙 (f ⁻¹ᵁ properSmoothBaseOpen f).toScheme)
      (f ∣_ properSmoothBaseOpen f)
      ((f ∣_ properSmoothBaseOpen f) ≫ (properSmoothBaseOpen f).ι) (properSmoothBaseOpen f).ι :=
    IsPullback.of_horiz_isIso_mono ⟨Category.id_comp _⟩
  exact MorphismProperty.of_isPullback (P := @Smooth) hpb hc

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Proper.SmoothBaseOpen
