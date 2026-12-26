import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.SourcePropertyOpenLocus
import Mathlib.AlgebraicGeometry.Morphisms.Proper
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 源端性质对应的基底开集 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Proper.SourcePropertyBaseOpen

noncomputable section

/-! 对固有族，在基底上去掉源端某一局部性质的成立轨迹的补集的像，就得到使族具有该性质的具体开集。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtSource P]
variable {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f]

def properSourcePropertyBaseOpen : S.Opens :=
  ⟨(f '' (SourcePropertyOpenLocus.sourcePropertyOpenLocus P f : Set X)ᶜ)ᶜ,
    (f.isClosedMap _ (SourcePropertyOpenLocus.sourcePropertyOpenLocus P f).isOpen.isClosed_compl).isOpen_compl⟩

omit [IsZariskiLocalAtSource P] in
theorem properSourcePropertyBaseOpen_preimage :
    f ⁻¹ᵁ properSourcePropertyBaseOpen P f ≤ SourcePropertyOpenLocus.sourcePropertyOpenLocus P f := by
  intro x hx
  by_contra h
  exact hx ⟨x, h, rfl⟩

theorem properSourcePropertyBaseOpen_restrict [P.IsStableUnderBaseChange] :
    P (f ∣_ properSourcePropertyBaseOpen P f) := by
  have hs : P ((f ⁻¹ᵁ properSourcePropertyBaseOpen P f).ι ≫ f) :=
    (SourcePropertyOpenLocus.sourcePropertyOpenLocus_iff P f _).mpr (properSourcePropertyBaseOpen_preimage P f)
  have hc : P ((f ∣_ properSourcePropertyBaseOpen P f) ≫ (properSourcePropertyBaseOpen P f).ι) := by
    rw [morphismRestrict_ι]
    exact hs
  have hpb : IsPullback (𝟙 (f ⁻¹ᵁ properSourcePropertyBaseOpen P f).toScheme)
      (f ∣_ properSourcePropertyBaseOpen P f)
      ((f ∣_ properSourcePropertyBaseOpen P f) ≫ (properSourcePropertyBaseOpen P f).ι)
      (properSourcePropertyBaseOpen P f).ι :=
    IsPullback.of_horiz_isIso_mono ⟨Category.id_comp _⟩
  exact MorphismProperty.of_isPullback (P := P) hpb hc

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Proper.SourcePropertyBaseOpen
