import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Section.ChartOverlaps
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Section.ProjectiveCharts
import Mathlib.AlgebraicGeometry.Gluing
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 由截面给出的射影态射 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.SectionsProjectiveMorphism

noncomputable section

/-! 若一族截面的非消失开集构成覆盖，则该截面族定义一个到相对射影空间的实际整体态射。
这里构造的是态射，尚未得到浸入或 HilbertConstruction 模概形。 -/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry

universe u

variable {S X : Scheme.{u}} {L : X.Modules} {n : ℕ}

/-- 由一族截面的非消失开集给出的实际开覆盖。 -/
def sectionOpenCover (s : Fin (n + 1) → (Line.Bundles.structureModule X ⟶ L))
    (hs : ∀ x : X, ∃ i, x ∈ Ample.LineBundles.sectionNonvanishing (s i)) : Scheme.OpenCover.{0} X where
  I₀ := Fin (n + 1)
  X i := (Ample.LineBundles.sectionNonvanishing (s i)).toScheme
  f i := (Ample.LineBundles.sectionNonvanishing (s i)).ι
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_, inferInstance⟩
    obtain ⟨i, hi⟩ := hs x
    exact ⟨i, ⟨⟨x, hi⟩, rfl⟩⟩

/-- 把各截面坐标图上的映射粘合为到整体基环上的射影空间的态射。 -/
def sectionAbsoluteMorphism (f : X ⟶ S) (s : Fin (n + 1) → (Line.Bundles.structureModule X ⟶ L))
    (hs : ∀ x : X, ∃ i, x ∈ Ample.LineBundles.sectionNonvanishing (s i)) :
    X ⟶ (Projective.ProjectivePresentations.affineProjectiveSpace Γ(S, ⊤) n).left :=
  (sectionOpenCover s hs).glueMorphisms (Section.ChartOverlaps.sectionAbsoluteChart f s) (Section.ChartOverlaps.sectionAbsoluteChart_overlap f s)

/-- 在每个非消失开集上，整体态射就是由截面之比显式给出的坐标图映射。 -/
theorem sectionAbsoluteMorphism_restrict (f : X ⟶ S)
    (s : Fin (n + 1) → (Line.Bundles.structureModule X ⟶ L))
    (hs : ∀ x : X, ∃ i, x ∈ Ample.LineBundles.sectionNonvanishing (s i)) (i : Fin (n + 1)) :
    (Ample.LineBundles.sectionNonvanishing (s i)).ι ≫ sectionAbsoluteMorphism f s hs = Section.ChartOverlaps.sectionAbsoluteChart f s i :=
  (sectionOpenCover s hs).ι_glueMorphisms (Section.ChartOverlaps.sectionAbsoluteChart f s) (Section.ChartOverlaps.sectionAbsoluteChart_overlap f s) i

theorem sectionAbsoluteChart_over (f : X ⟶ S)
    (s : Fin (n + 1) → (Line.Bundles.structureModule X ⟶ L)) (i : Fin (n + 1)) :
    Section.ChartOverlaps.sectionAbsoluteChart f s i ≫ (Projective.ProjectivePresentations.affineProjectiveSpace Γ(S, ⊤) n).hom =
      ((Ample.LineBundles.sectionNonvanishing (s i)).ι ≫ f) ≫ S.toSpecΓ :=
  (ProjectiveChart.Evaluation.projectiveChartMap_over ((Ample.LineBundles.sectionNonvanishing (s i)).ι ≫ f).appTop.hom
    (fun k => Section.Frames.sectionRatio (s i) (s k)) i (Section.Frames.sectionRatio_self (s i))).trans
      (Scheme.toSpecΓ_naturality ((Ample.LineBundles.sectionNonvanishing (s i)).ι ≫ f)).symm

/-- 粘合所得态射到基环的结构映射正是指定的映射。 -/
theorem sectionAbsoluteMorphism_over (f : X ⟶ S)
    (s : Fin (n + 1) → (Line.Bundles.structureModule X ⟶ L))
    (hs : ∀ x : X, ∃ i, x ∈ Ample.LineBundles.sectionNonvanishing (s i)) :
    sectionAbsoluteMorphism f s hs ≫ (Projective.ProjectivePresentations.affineProjectiveSpace Γ(S, ⊤) n).hom = f ≫ S.toSpecΓ := by
  apply (sectionOpenCover s hs).hom_ext
  intro i
  exact (Category.assoc (Ample.LineBundles.sectionNonvanishing (s i)).ι _ _).symm.trans
    ((congrArg (fun a => a ≫ (Projective.ProjectivePresentations.affineProjectiveSpace Γ(S, ⊤) n).hom)
      (sectionAbsoluteMorphism_restrict f s hs i)).trans
        ((sectionAbsoluteChart_over f s i).trans (Category.assoc _ _ _)))

/-- 非消失开集构成覆盖的截面族定义一个到相对射影空间的态射。 -/
def sectionProjectiveMorphism (f : X ⟶ S) (s : Fin (n + 1) → (Line.Bundles.structureModule X ⟶ L))
    (hs : ∀ x : X, ∃ i, x ∈ Ample.LineBundles.sectionNonvanishing (s i)) : Over.mk f ⟶ Projective.ProjectivePresentations.projectiveSpaceOver S n :=
  Over.homMk (pullback.lift (sectionAbsoluteMorphism f s hs) f (sectionAbsoluteMorphism_over f s hs))
    (pullback.lift_snd _ _ _)

/-- 所构造的相对态射位于原概形态射之上。 -/
theorem sectionProjectiveMorphism_over (f : X ⟶ S)
    (s : Fin (n + 1) → (Line.Bundles.structureModule X ⟶ L))
    (hs : ∀ x : X, ∃ i, x ∈ Ample.LineBundles.sectionNonvanishing (s i)) :
    (sectionProjectiveMorphism f s hs).left ≫ (Projective.ProjectivePresentations.projectiveSpaceOver S n).hom = f :=
  (sectionProjectiveMorphism f s hs).w

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.SectionsProjectiveMorphism
