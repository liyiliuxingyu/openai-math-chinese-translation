import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.GeneratingPowerFamily
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.SelectedSectionEmbedding
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Ample.FiniteMorphism
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 射影表示 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-!
仿射基上带丰沛线丛的固有概形容许到该基上的
射影空间的一个具体闭浸入。
-/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry

universe u

variable {X S : Scheme.{u}}

/-- 在仿射基上的固有概形上，由同一个线丛给出的
仿射非零开覆盖产生射影表示。 -/
theorem Line.Bundles.LineBundle.projectivePresentation_of_section_cover (L : Line.Bundles.LineBundle X)
    [CompactSpace X] [X.IsSeparated] (f : X ⟶ S) [IsProper f] [IsAffine S] {k : ℕ}
    (s : Fin (k + 1) → (Line.Bundles.structureModule X ⟶ L.sheaf))
    (hs : ∀ x : X, ∃ i, x ∈ Ample.LineBundles.sectionNonvanishing (s i))
    (ha : ∀ i, IsAffineOpen (Ample.LineBundles.sectionNonvanishing (s i))) :
    Nonempty (Projective.ProjectivePresentations.ProjectivePresentation (Over.mk f)) := by
  obtain ⟨d, hd, n, q, j, hq, hgen⟩ := L.generating_power_family f s ha
  have hD (i : Fin (k + 1)) : Ample.LineBundles.sectionNonvanishing (q (j i)) = Ample.LineBundles.sectionNonvanishing (s i) :=
    (congrArg Ample.LineBundles.sectionNonvanishing (hq i)).trans (Section.PowerLocus.sectionNonvanishing_tensorPowerSection (s i) d hd)
  have hcover : ∀ x : X, ∃ i, x ∈ Ample.LineBundles.sectionNonvanishing (q (j i)) := by
    intro x
    obtain ⟨i, hi⟩ := hs x
    exact ⟨i, (congrArg (fun U : X.Opens => x ∈ U) (hD i)).mpr hi⟩
  have hsq : ∀ x : X, ∃ l, x ∈ Ample.LineBundles.sectionNonvanishing (q l) := by
    intro x
    obtain ⟨i, hi⟩ := hcover x
    exact ⟨j i, hi⟩
  have haq (i : Fin (k + 1)) : IsAffineOpen (Ample.LineBundles.sectionNonvanishing (q (j i))) :=
    (congrArg IsAffineOpen (hD i)).mpr (ha i)
  have habs : IsClosedImmersion (SectionsProjectiveMorphism.sectionAbsoluteMorphism f q hsq) :=
    SelectedSectionEmbedding.sectionAbsoluteMorphism_closedImmersion_of_selected f q hsq j hcover haq hgen
  let a := SectionsProjectiveMorphism.sectionProjectiveMorphism f q hsq
  let p : (Projective.ProjectivePresentations.projectiveSpaceOver S n).left ⟶ (Projective.ProjectivePresentations.affineProjectiveSpace Γ(S, ⊤) n).left :=
    pullback.fst (Projective.ProjectivePresentations.affineProjectiveSpace Γ(S, ⊤) n).hom S.toSpecΓ
  have hp : a.left ≫ p = SectionsProjectiveMorphism.sectionAbsoluteMorphism f q hsq := pullback.lift_fst _ _ _
  have : IsClosedImmersion (a.left ≫ p) := hp.symm ▸ habs
  have : IsIso p := inferInstanceAs
    (IsIso (pullback.fst (Projective.ProjectivePresentations.affineProjectiveSpace Γ(S, ⊤) n).hom S.toSpecΓ))
  exact ⟨⟨n, a, IsClosedImmersion.of_comp a.left p⟩⟩

/-- 仿射基上的固有概形的丰沛性给出到同一基上的
有限维射影空间的闭浸入。 -/
theorem Line.Bundles.LineBundle.IsAmple.exists_projectivePresentation {L : Line.Bundles.LineBundle X}
    (hL : L.IsAmple) (f : X ⟶ S) [IsProper f] [IsAffine S] :
    Nonempty (Projective.ProjectivePresentations.ProjectivePresentation (Over.mk f)) := by
  have : CompactSpace X := ⟨hL.1⟩
  have : X.IsSeparated := ⟨(terminal.comp_from f) ▸
    (inferInstance : IsSeparated (f ≫ terminal.from S))⟩
  obtain ⟨d, _hd, k, s, hs, ha⟩ := hL.projective_section_family
  exact (L.tensorPower d).projectivePresentation_of_section_cover f s hs ha

/-- 由丰沛线丛给出的选定的具体射影表示。 -/
def Line.Bundles.LineBundle.IsAmple.projectivePresentation {L : Line.Bundles.LineBundle X}
    (hL : L.IsAmple) (f : X ⟶ S) [IsProper f] [IsAffine S] :
    Projective.ProjectivePresentations.ProjectivePresentation (Over.mk f) :=
  (hL.exists_projectivePresentation f).some

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
