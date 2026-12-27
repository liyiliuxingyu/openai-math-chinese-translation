import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Section.Embedding
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ProjectiveChart.Generators
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 射影表示 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Section.ProjectivePresentation

noncomputable section

/-!
从给出覆盖且截面比满足生成条件的截面构造射影表示。
生成条件在实际的仿射坐标环中表述，所用的代数结构
由给定的结构态射诱导。
-/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {S X : Scheme.{u}} {L : X.Modules} {n : ℕ}

/-- 截面族的比值在基底的整体函数环上生成
每个非消失坐标图的坐标环。 -/
def SectionRatiosGenerate (f : X ⟶ S)
    (s : Fin (n + 1) → (Line.Bundles.structureModule X ⟶ L)) : Prop :=
  ∀ i, letI := ((Ample.LineBundles.sectionNonvanishing (s i)).ι ≫ f).appTop.hom.toAlgebra
    Algebra.adjoin Γ(S, ⊤) (Set.range (fun k => Frames.sectionRatio (s i) (s k))) = ⊤

theorem SectionRatiosGenerate.surjective {f : X ⟶ S}
    {s : Fin (n + 1) → (Line.Bundles.structureModule X ⟶ L)} (h : SectionRatiosGenerate f s)
    (i : Fin (n + 1)) : Function.Surjective
      (ProjectiveChart.Evaluation.projectiveChartEvaluation ((Ample.LineBundles.sectionNonvanishing (s i)).ι ≫ f).appTop.hom
        (fun k => Frames.sectionRatio (s i) (s k)) i (Frames.sectionRatio_self (s i))) := by
  let := ((Ample.LineBundles.sectionNonvanishing (s i)).ι ≫ f).appTop.hom.toAlgebra
  exact ProjectiveChart.Generators.projectiveChartEvaluation_surjective (R := Γ(S, ⊤))
    (fun k => Frames.sectionRatio (s i) (s k)) i (Frames.sectionRatio_self (s i)) (h i)

/-- 从截面给出的覆盖构造仿射基底上的具体射影表示，
其中非消失开集是仿射的，且截面比满足生成条件。 -/
def projectivePresentationOfSections (f : X ⟶ S) [IsAffine S]
    (s : Fin (n + 1) → (Line.Bundles.structureModule X ⟶ L))
    (hs : ∀ x : X, ∃ i, x ∈ Ample.LineBundles.sectionNonvanishing (s i))
    (ha : ∀ i, IsAffineOpen (Ample.LineBundles.sectionNonvanishing (s i)))
    (hgen : SectionRatiosGenerate f s) : Projective.ProjectivePresentations.ProjectivePresentation (Over.mk f) where
  dimension := n
  embedding := SectionsProjectiveMorphism.sectionProjectiveMorphism f s hs
  closedImmersion := Embedding.sectionProjectiveMorphism_closedImmersion f s hs ha hgen.surjective

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Section.ProjectivePresentation
