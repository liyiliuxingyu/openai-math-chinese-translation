import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Section.ProjectivePresentation
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 选定截面给出的嵌入 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.SelectedSectionEmbedding

noncomputable section

/-!
对于由截面给出的固有态射，若其一族坐标图覆盖源概形，且各坐标映射
均为满射，则该态射是闭浸入。无须假定其余分子截面的
非零开集是仿射的。
-/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry _root_.TopologicalSpace

universe u v

variable {S X : Scheme.{u}} {L : X.Modules} {n : ℕ}

/-- 在一个仿射非零开集上，求值映射为满射可推出相应的坐标图映射是闭浸入。 -/
theorem sectionAffineChart_closedImmersion (f : X ⟶ S)
    (s : Fin (n + 1) → (Line.Bundles.structureModule X ⟶ L)) (i : Fin (n + 1))
    (ha : IsAffineOpen (Ample.LineBundles.sectionNonvanishing (s i)))
    (hgen : Function.Surjective
      (ProjectiveChart.Evaluation.projectiveChartEvaluation ((Ample.LineBundles.sectionNonvanishing (s i)).ι ≫ f).appTop.hom
        (fun k => Section.Frames.sectionRatio (s i) (s k)) i (Section.Frames.sectionRatio_self (s i)))) :
    IsClosedImmersion (Section.Embedding.sectionAffineChart f s i) := by
  have : IsAffine (Ample.LineBundles.sectionNonvanishing (s i)).toScheme := ha
  have hspec : IsClosedImmersion (Spec.map (CommRingCat.ofHom
      (ProjectiveChart.Evaluation.projectiveChartEvaluation ((Ample.LineBundles.sectionNonvanishing (s i)).ι ≫ f).appTop.hom
        (fun k => Section.Frames.sectionRatio (s i) (s k)) i (Section.Frames.sectionRatio_self (s i))))) :=
    IsClosedImmersion.spec_of_surjective _ hgen
  have hto : IsClosedImmersion (Ample.LineBundles.sectionNonvanishing (s i)).toScheme.toSpecΓ := by
    infer_instance
  exact @IsClosedImmersion.comp _ _ _ _ _ hto hspec

/-- 若选定的仿射坐标图构成覆盖，且截面之比生成相应的坐标环，则得到预浸入。 -/
theorem sectionAbsoluteMorphism_preimmersion_of_selected (f : X ⟶ S)
    (s : Fin (n + 1) → (Line.Bundles.structureModule X ⟶ L))
    (hs : ∀ x : X, ∃ i, x ∈ Ample.LineBundles.sectionNonvanishing (s i))
    {ι : Type v} (j : ι → Fin (n + 1))
    (hcover : ∀ x : X, ∃ i, x ∈ Ample.LineBundles.sectionNonvanishing (s (j i)))
    (ha : ∀ i, IsAffineOpen (Ample.LineBundles.sectionNonvanishing (s (j i))))
    (hgen : ∀ i, Function.Surjective
      (ProjectiveChart.Evaluation.projectiveChartEvaluation ((Ample.LineBundles.sectionNonvanishing (s (j i))).ι ≫ f).appTop.hom
        (fun k => Section.Frames.sectionRatio (s (j i)) (s k)) (j i) (Section.Frames.sectionRatio_self (s (j i))))) :
    IsPreimmersion (SectionsProjectiveMorphism.sectionAbsoluteMorphism f s hs) := by
  let a := SectionsProjectiveMorphism.sectionAbsoluteMorphism f s hs
  have : MorphismProperty.RespectsRight (@IsPreimmersion) (@IsOpenImmersion) := ⟨by
    intro _ _ _ g hg f hf
    have : IsOpenImmersion g := hg
    have : IsPreimmersion f := hf
    infer_instance⟩
  have : MorphismProperty.HasOfPostcompProperty (@IsPreimmersion) (@IsOpenImmersion) := ⟨by
    intro _ _ _ f g hg hfg
    have : IsOpenImmersion g := hg
    have : IsPreimmersion (f ≫ g) := hfg
    exact IsPreimmersion.of_comp f g⟩
  apply IsZariskiLocalAtTarget.of_forall_source_exists_preimage (P := @IsPreimmersion) a
  intro x
  obtain ⟨i, hi⟩ := hcover x
  let V := Proj.basicOpen (Projective.ProjectivePresentations.coordinateGrading Γ(S, ⊤) n) (MvPolynomial.X (j i))
  have he : a ⁻¹ᵁ V = Ample.LineBundles.sectionNonvanishing (s (j i)) :=
    ProjectiveChart.Preimages.sectionAbsoluteMorphism_preimage f s hs (j i)
  refine ⟨V, (congrArg (fun U : X.Opens => x ∈ U) he).mpr hi, ?_⟩
  have hchart : IsClosedImmersion (Section.Embedding.sectionAffineChart f s (j i)) :=
    sectionAffineChart_closedImmersion f s (j i) (ha i) (hgen i)
  have hopen : IsOpenImmersion (Proj.awayι (Projective.ProjectivePresentations.coordinateGrading Γ(S, ⊤) n)
      (MvPolynomial.X (j i)) (MvPolynomial.isHomogeneous_X Γ(S, ⊤) (j i)) Nat.zero_lt_one) := by
    change IsOpenImmersion ((Proj.basicOpenIsoSpec (Projective.ProjectivePresentations.coordinateGrading Γ(S, ⊤) n)
      (MvPolynomial.X (j i)) (MvPolynomial.isHomogeneous_X Γ(S, ⊤) (j i)) Nat.zero_lt_one).inv ≫ V.ι)
    infer_instance
  have hpre : IsPreimmersion (Section.Embedding.sectionAffineChart f s (j i)) := inferInstance
  have hcomp : IsPreimmersion (Section.Embedding.sectionAffineChart f s (j i) ≫
      Proj.awayι (Projective.ProjectivePresentations.coordinateGrading Γ(S, ⊤) n) (MvPolynomial.X (j i))
        (MvPolynomial.isHomogeneous_X Γ(S, ⊤) (j i)) Nat.zero_lt_one) :=
    @IsPreimmersion.comp _ _ _ (Section.Embedding.sectionAffineChart f s (j i)) _ hpre inferInstance
  have habs : IsPreimmersion (Section.ChartOverlaps.sectionAbsoluteChart f s (j i)) :=
    (congrArg IsPreimmersion (Section.Embedding.sectionAffineChart_away f s (j i))).mp hcomp
  have hres : IsPreimmersion ((Ample.LineBundles.sectionNonvanishing (s (j i))).ι ≫ a) :=
    (congrArg IsPreimmersion (SectionsProjectiveMorphism.sectionAbsoluteMorphism_restrict f s hs (j i))).mpr habs
  exact (congrArg (fun U : X.Opens => IsPreimmersion (U.ι ≫ a)) he).mpr hres

/-- 由固有性可知，选定的仿射坐标图所给出的浸入是闭浸入。 -/
theorem sectionAbsoluteMorphism_closedImmersion_of_selected (f : X ⟶ S)
    [IsProper f] [IsAffine S]
    (s : Fin (n + 1) → (Line.Bundles.structureModule X ⟶ L))
    (hs : ∀ x : X, ∃ i, x ∈ Ample.LineBundles.sectionNonvanishing (s i))
    {ι : Type v} (j : ι → Fin (n + 1))
    (hcover : ∀ x : X, ∃ i, x ∈ Ample.LineBundles.sectionNonvanishing (s (j i)))
    (ha : ∀ i, IsAffineOpen (Ample.LineBundles.sectionNonvanishing (s (j i))))
    (hgen : ∀ i, Function.Surjective
      (ProjectiveChart.Evaluation.projectiveChartEvaluation ((Ample.LineBundles.sectionNonvanishing (s (j i))).ι ≫ f).appTop.hom
        (fun k => Section.Frames.sectionRatio (s (j i)) (s k)) (j i) (Section.Frames.sectionRatio_self (s (j i))))) :
    IsClosedImmersion (SectionsProjectiveMorphism.sectionAbsoluteMorphism f s hs) := by
  have : IsPreimmersion (SectionsProjectiveMorphism.sectionAbsoluteMorphism f s hs) :=
    sectionAbsoluteMorphism_preimmersion_of_selected f s hs j hcover ha hgen
  have : IsProper (SectionsProjectiveMorphism.sectionAbsoluteMorphism f s hs) := Affine.SectionMorphism.sectionAbsoluteMorphism_proper f s hs
  apply IsClosedImmersion.of_isPreimmersion
  exact (SectionsProjectiveMorphism.sectionAbsoluteMorphism f s hs).isClosedMap.isClosed_range

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.SelectedSectionEmbedding
