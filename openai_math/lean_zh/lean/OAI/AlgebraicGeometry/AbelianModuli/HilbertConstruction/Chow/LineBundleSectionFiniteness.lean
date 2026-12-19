import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Closed.LineBundleSectionFiniteness
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.ProjectiveChowModification
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 线丛截面的有限性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Chow

noncomputable section

/-! 所构造的 Chow 改造上的每个实际线丛，其整体截面在诺特仿射系数基底上构成有限生成模。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {R : Type u} [CommRing R] [IsNoetherianRing R]
variable {X : Scheme.{u}} {f : X ⟶ Spec (.of R)}

theorem Modification.ChowModification.Model.lineBundleSections_finite (D : Modification.ChowModification.Model f) (L : Line.Bundles.LineBundle D.scheme) :
    Module.Finite R ((Coefficient.GlobalSectionsFunctor.schemeGlobalSectionsFunctor (D.projection ≫ f)).obj L.sheaf) :=
  D.projectivePresentation.lineBundleSections_finite L

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Chow
