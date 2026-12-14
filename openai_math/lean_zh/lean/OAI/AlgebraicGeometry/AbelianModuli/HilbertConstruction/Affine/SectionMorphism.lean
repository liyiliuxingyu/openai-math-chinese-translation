import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ProjectiveChart.Preimages
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.StandardProjectiveCharts
import Mathlib.AlgebraicGeometry.Morphisms.Proper
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 截面态射 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.SectionMorphism

noncomputable section

/-! 由仿射的非消失开集构造的射影态射的仿射性与有限性。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {S X : Scheme.{u}} {L : X.Modules} {n : ℕ}

/-- 若各截面的非消失开集为仿射的，则所构造的射影态射是仿射的。 -/
theorem sectionAbsoluteMorphism_affine (f : X ⟶ S)
    (s : Fin (n + 1) → (Line.Bundles.structureModule X ⟶ L))
    (hs : ∀ x : X, ∃ i, x ∈ Ample.LineBundles.sectionNonvanishing (s i))
    (ha : ∀ i, IsAffineOpen (Ample.LineBundles.sectionNonvanishing (s i))) :
    IsAffineHom (SectionsProjectiveMorphism.sectionAbsoluteMorphism f s hs) := by
  apply isAffineHom_of_forall_exists_isAffineOpen
  intro x
  obtain ⟨i, hi⟩ := StandardProjectiveCharts.standardProjectiveCharts_cover Γ(S, ⊤) n x
  refine ⟨Proj.basicOpen (Projective.ProjectivePresentations.coordinateGrading Γ(S, ⊤) n) (MvPolynomial.X i), hi,
    StandardProjectiveCharts.standardProjectiveChart_isAffine Γ(S, ⊤) n i, ?_⟩
  rw [ProjectiveChart.Preimages.sectionAbsoluteMorphism_preimage]
  exact ha i

/-- 在仿射基上固有这一条件使构造出的绝对射影态射也是固有的。 -/
theorem sectionAbsoluteMorphism_proper (f : X ⟶ S) [IsProper f] [IsAffine S]
    (s : Fin (n + 1) → (Line.Bundles.structureModule X ⟶ L))
    (hs : ∀ x : X, ∃ i, x ∈ Ample.LineBundles.sectionNonvanishing (s i)) :
    IsProper (SectionsProjectiveMorphism.sectionAbsoluteMorphism f s hs) := by
  have : IsProper (SectionsProjectiveMorphism.sectionAbsoluteMorphism f s hs ≫ (Projective.ProjectivePresentations.affineProjectiveSpace Γ(S, ⊤) n).hom) :=
    (SectionsProjectiveMorphism.sectionAbsoluteMorphism_over f s hs).symm ▸ inferInstance
  exact IsProper.of_comp _ (Projective.ProjectivePresentations.affineProjectiveSpace Γ(S, ⊤) n).hom

/-- 对仿射基上的固有概形，仿射的非消失开覆盖给出到实际射影空间的有限
态射。 -/
theorem sectionAbsoluteMorphism_finite (f : X ⟶ S) [IsProper f] [IsAffine S]
    (s : Fin (n + 1) → (Line.Bundles.structureModule X ⟶ L))
    (hs : ∀ x : X, ∃ i, x ∈ Ample.LineBundles.sectionNonvanishing (s i))
    (ha : ∀ i, IsAffineOpen (Ample.LineBundles.sectionNonvanishing (s i))) :
    IsFinite (SectionsProjectiveMorphism.sectionAbsoluteMorphism f s hs) :=
  IsFinite.iff_isProper_and_isAffineHom.mpr
    ⟨sectionAbsoluteMorphism_proper f s hs, sectionAbsoluteMorphism_affine f s hs ha⟩

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.SectionMorphism
