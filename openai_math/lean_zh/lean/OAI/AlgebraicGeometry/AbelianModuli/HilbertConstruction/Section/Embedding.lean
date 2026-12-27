import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.SectionMorphism
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 嵌入 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Section.Embedding

noncomputable section

/-!
为 HilbertConstruction 构造的截面态射的显式闭浸入判据。
要求实际的截面比值坐标图映射为满射。
-/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry

universe u

variable {S X : Scheme.{u}} {L : X.Modules} {n : ℕ}

private theorem standardChart_openImmersion (R : Type u) [CommRing R] (n : ℕ)
    (i : Fin (n + 1)) :
    IsOpenImmersion (Proj.awayι (Projective.ProjectivePresentations.coordinateGrading R n) (MvPolynomial.X i)
      (MvPolynomial.isHomogeneous_X R i) Nat.zero_lt_one) := by
  change IsOpenImmersion ((Proj.basicOpenIsoSpec (Projective.ProjectivePresentations.coordinateGrading R n) (MvPolynomial.X i)
    (MvPolynomial.isHomogeneous_X R i) Nat.zero_lt_one).inv ≫
    (Proj.basicOpen (Projective.ProjectivePresentations.coordinateGrading R n) (MvPolynomial.X i)).ι)
  infer_instance

/-- 从一个截面的非零开集到相应射影空间的仿射坐标图的映射。 -/
def sectionAffineChart (f : X ⟶ S)
    (s : Fin (n + 1) → (Line.Bundles.structureModule X ⟶ L)) (i : Fin (n + 1)) :
    (Ample.LineBundles.sectionNonvanishing (s i)).toScheme ⟶ Spec (.of (ProjectiveChart.Evaluation.projectiveChartRing Γ(S, ⊤) n i)) :=
  (Ample.LineBundles.sectionNonvanishing (s i)).toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
    (ProjectiveChart.Evaluation.projectiveChartEvaluation ((Ample.LineBundles.sectionNonvanishing (s i)).ι ≫ f).appTop.hom
      (fun k => Frames.sectionRatio (s i) (s k)) i (Frames.sectionRatio_self (s i))))

theorem sectionAffineChart_away (f : X ⟶ S)
    (s : Fin (n + 1) → (Line.Bundles.structureModule X ⟶ L)) (i : Fin (n + 1)) :
    sectionAffineChart f s i ≫ Proj.awayι (Projective.ProjectivePresentations.coordinateGrading Γ(S, ⊤) n) (MvPolynomial.X i)
      (MvPolynomial.isHomogeneous_X Γ(S, ⊤) i) Nat.zero_lt_one = ChartOverlaps.sectionAbsoluteChart f s i := rfl

/-- 利用已算出的坐标图原像，得到仿射坐标图方块是拉回方块。 -/
theorem sectionAffineChart_isPullback (f : X ⟶ S)
    (s : Fin (n + 1) → (Line.Bundles.structureModule X ⟶ L))
    (hs : ∀ x : X, ∃ i, x ∈ Ample.LineBundles.sectionNonvanishing (s i)) (i : Fin (n + 1)) :
    IsPullback (sectionAffineChart f s i) (Ample.LineBundles.sectionNonvanishing (s i)).ι
      (Proj.awayι (Projective.ProjectivePresentations.coordinateGrading Γ(S, ⊤) n) (MvPolynomial.X i)
        (MvPolynomial.isHomogeneous_X Γ(S, ⊤) i) Nat.zero_lt_one)
      (SectionsProjectiveMorphism.sectionAbsoluteMorphism f s hs) := by
  have := standardChart_openImmersion Γ(S, ⊤) n i
  apply IsOpenImmersion.isPullback
  · exact (SectionsProjectiveMorphism.sectionAbsoluteMorphism_restrict f s hs i).trans (sectionAffineChart_away f s i).symm
  · exact (congrArg (fun U : (Projective.ProjectivePresentations.affineProjectiveSpace Γ(S, ⊤) n).left.Opens =>
        SectionsProjectiveMorphism.sectionAbsoluteMorphism f s hs ⁻¹ᵁ U)
      (Proj.opensRange_awayι (Projective.ProjectivePresentations.coordinateGrading Γ(S, ⊤) n) (MvPolynomial.X i)
        (MvPolynomial.isHomogeneous_X Γ(S, ⊤) i) Nat.zero_lt_one)).trans
      ((ProjectiveChart.Preimages.sectionAbsoluteMorphism_preimage f s hs i).trans
        (Ample.LineBundles.sectionNonvanishing (s i)).opensRange_ι.symm)

/-- 标准坐标图环的仿射谱覆盖射影空间。 -/
def standardProjectiveAffineCover (R : Type u) [CommRing R] (n : ℕ) :
    Scheme.OpenCover.{0} (Projective.ProjectivePresentations.affineProjectiveSpace R n).left where
  I₀ := Fin (n + 1)
  X i := Spec (.of (ProjectiveChart.Evaluation.projectiveChartRing R n i))
  f i := Proj.awayι (Projective.ProjectivePresentations.coordinateGrading R n) (MvPolynomial.X i)
    (MvPolynomial.isHomogeneous_X R i) Nat.zero_lt_one
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_, fun i => standardChart_openImmersion R n i⟩
    obtain ⟨i, hi⟩ := StandardProjectiveCharts.standardProjectiveCharts_cover R n x
    have := standardChart_openImmersion R n i
    refine ⟨i, ?_⟩
    change x ∈ (Proj.awayι (Projective.ProjectivePresentations.coordinateGrading R n) (MvPolynomial.X i)
      (MvPolynomial.isHomogeneous_X R i) Nat.zero_lt_one).opensRange
    exact (congrArg (fun U : (Projective.ProjectivePresentations.affineProjectiveSpace R n).left.Opens => x ∈ U)
      (Proj.opensRange_awayι (Projective.ProjectivePresentations.coordinateGrading R n) (MvPolynomial.X i)
        (MvPolynomial.isHomogeneous_X R i) Nat.zero_lt_one)).to_iff.mpr hi

/-- 坐标图上的求值映射为满射时，截面态射是闭浸入。 -/
theorem sectionAbsoluteMorphism_closedImmersion (f : X ⟶ S)
    (s : Fin (n + 1) → (Line.Bundles.structureModule X ⟶ L))
    (hs : ∀ x : X, ∃ i, x ∈ Ample.LineBundles.sectionNonvanishing (s i))
    (ha : ∀ i, IsAffineOpen (Ample.LineBundles.sectionNonvanishing (s i)))
    (hgen : ∀ i, Function.Surjective
      (ProjectiveChart.Evaluation.projectiveChartEvaluation ((Ample.LineBundles.sectionNonvanishing (s i)).ι ≫ f).appTop.hom
        (fun k => Frames.sectionRatio (s i) (s k)) i (Frames.sectionRatio_self (s i)))) :
    IsClosedImmersion (SectionsProjectiveMorphism.sectionAbsoluteMorphism f s hs) := by
  apply IsZariskiLocalAtTarget.of_openCover (P := @IsClosedImmersion)
    (standardProjectiveAffineCover Γ(S, ⊤) n)
  intro i
  have : IsAffine (Ample.LineBundles.sectionNonvanishing (s i)).toScheme := ha i
  have hspec : IsClosedImmersion (Spec.map (CommRingCat.ofHom
      (ProjectiveChart.Evaluation.projectiveChartEvaluation ((Ample.LineBundles.sectionNonvanishing (s i)).ι ≫ f).appTop.hom
        (fun k => Frames.sectionRatio (s i) (s k)) i (Frames.sectionRatio_self (s i))))) :=
    IsClosedImmersion.spec_of_surjective _ (hgen i)
  have hto : IsClosedImmersion (Ample.LineBundles.sectionNonvanishing (s i)).toScheme.toSpecΓ := by
    infer_instance
  have hchart : IsClosedImmersion (sectionAffineChart f s i) :=
    @IsClosedImmersion.comp _ _ _ _ _ hto hspec
  let h := (sectionAffineChart_isPullback f s hs i).flip
  have hh : IsClosedImmersion (h.isoPullback.inv ≫ sectionAffineChart f s i) :=
    @IsClosedImmersion.comp _ _ _ _ _ inferInstance hchart
  have he : h.isoPullback.inv ≫ sectionAffineChart f s i =
      (standardProjectiveAffineCover Γ(S, ⊤) n).pullbackHom (SectionsProjectiveMorphism.sectionAbsoluteMorphism f s hs) i :=
    h.isoPullback_inv_snd
  exact he ▸ hh

/-- 当基底为仿射概形时，同一判据给出到
相对射影空间的闭浸入。 -/
theorem sectionProjectiveMorphism_closedImmersion (f : X ⟶ S) [IsAffine S]
    (s : Fin (n + 1) → (Line.Bundles.structureModule X ⟶ L))
    (hs : ∀ x : X, ∃ i, x ∈ Ample.LineBundles.sectionNonvanishing (s i))
    (ha : ∀ i, IsAffineOpen (Ample.LineBundles.sectionNonvanishing (s i)))
    (hgen : ∀ i, Function.Surjective
      (ProjectiveChart.Evaluation.projectiveChartEvaluation ((Ample.LineBundles.sectionNonvanishing (s i)).ι ≫ f).appTop.hom
        (fun k => Frames.sectionRatio (s i) (s k)) i (Frames.sectionRatio_self (s i)))) :
    IsClosedImmersion (SectionsProjectiveMorphism.sectionProjectiveMorphism f s hs).left := by
  let p : (Projective.ProjectivePresentations.projectiveSpaceOver S n).left ⟶ (Projective.ProjectivePresentations.affineProjectiveSpace Γ(S, ⊤) n).left :=
    pullback.fst (Projective.ProjectivePresentations.affineProjectiveSpace Γ(S, ⊤) n).hom S.toSpecΓ
  have hp : (SectionsProjectiveMorphism.sectionProjectiveMorphism f s hs).left ≫ p = SectionsProjectiveMorphism.sectionAbsoluteMorphism f s hs :=
    pullback.lift_fst _ _ _
  have : IsClosedImmersion ((SectionsProjectiveMorphism.sectionProjectiveMorphism f s hs).left ≫ p) :=
    hp.symm ▸ sectionAbsoluteMorphism_closedImmersion f s hs ha hgen
  have : IsIso p := inferInstanceAs
    (IsIso (pullback.fst (Projective.ProjectivePresentations.affineProjectiveSpace Γ(S, ⊤) n).hom S.toSpecΓ))
  exact IsClosedImmersion.of_comp _ p

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Section.Embedding
