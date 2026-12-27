import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ProjectiveChart.Evaluation
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Section.Frames
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 射影坐标图 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Section.ProjectiveCharts

noncomputable section

/-! 由实际的线丛截面之比定义的到相对射影空间的局部态射。 -/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry

universe u

variable {S T X : Scheme.{u}} {n : ℕ}

/-- 任意基底上的归一化正则坐标定义一个相对射影坐标图映射。 -/
def projectiveChartMapOver (f : T ⟶ S) (v : Fin (n + 1) → Γ(T, ⊤))
    (i : Fin (n + 1)) (hi : v i = 1) : Over.mk f ⟶ Projective.ProjectivePresentations.projectiveSpaceOver S n := by
  let p := ProjectiveChart.Evaluation.projectiveChartMap f.appTop.hom v i hi
  have hp : p ≫ (Projective.ProjectivePresentations.affineProjectiveSpace Γ(S, ⊤) n).hom = f ≫ S.toSpecΓ :=
    (ProjectiveChart.Evaluation.projectiveChartMap_over f.appTop.hom v i hi).trans (Scheme.toSpecΓ_naturality f).symm
  exact Over.homMk (pullback.lift p f hp) (pullback.lift_snd p f hp)

/-- 在一个截面不消失的开集上，以它为分母的截面比定义一个射影坐标图映射。 -/
def sectionProjectiveChart {L : X.Modules} (f : X ⟶ S)
    (s : Fin (n + 1) → (Line.Bundles.structureModule X ⟶ L)) (i : Fin (n + 1)) :
    Over.mk ((Ample.LineBundles.sectionNonvanishing (s i)).ι ≫ f) ⟶ Projective.ProjectivePresentations.projectiveSpaceOver S n :=
  projectiveChartMapOver ((Ample.LineBundles.sectionNonvanishing (s i)).ι ≫ f)
    (fun j => Frames.sectionRatio (s i) (s j)) i (Frames.sectionRatio_self (s i))

/-- 所构造的坐标图映射与原来通向基底的态射交换。 -/
theorem sectionProjectiveChart_over {L : X.Modules} (f : X ⟶ S)
    (s : Fin (n + 1) → (Line.Bundles.structureModule X ⟶ L)) (i : Fin (n + 1)) :
    (sectionProjectiveChart f s i).left ≫ (Projective.ProjectivePresentations.projectiveSpaceOver S n).hom =
      (Ample.LineBundles.sectionNonvanishing (s i)).ι ≫ f :=
  (sectionProjectiveChart f s i).w

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Section.ProjectiveCharts
