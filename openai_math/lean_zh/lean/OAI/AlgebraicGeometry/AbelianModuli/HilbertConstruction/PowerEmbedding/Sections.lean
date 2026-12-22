import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Power.ProjectiveEmbeddings
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Coefficient.RingSectionBasis
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 截面 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 保留幂嵌入的完整整体截面基。
这样，在构造标架变换的商时就能区分由整个截面空间给出的嵌入
与由真子系统给出的嵌入。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
universe u
variable {S : Scheme.{u}} {X : Over S} {L : Line.Bundles.LineBundle X.left}

structure Power.ProjectiveEmbeddings.PowerProjectiveEmbedding.CompleteSectionData (E : Power.ProjectiveEmbeddings.PowerProjectiveEmbedding L X.hom) where
  basis : Module.Basis (Fin (E.dimension + 1)) Γ(S, ⊤)
    ((Coefficient.GlobalSectionsFunctor.coefficientGlobalSectionsFunctor X.hom.appTop.hom).obj E.power.sheaf)
  sections_eq : E.sections = Coefficient.RingSectionBasis.coefficientRingBasisFamily X.hom.appTop.hom E.power.sheaf basis

def Power.ProjectiveEmbeddings.PowerProjectiveEmbedding.HasCompleteSections (E : Power.ProjectiveEmbeddings.PowerProjectiveEmbedding L X.hom) : Prop := Nonempty E.CompleteSectionData

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
