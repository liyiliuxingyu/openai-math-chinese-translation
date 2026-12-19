import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.RelativeProjective.TwistingSectionsFinite
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Chow.AmpleLine
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 丰沛线丛幂次的截面模的有限性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 在所构造的 Chow 改造上，丰沛线丛的各次幂的实际整体截面在诺特系数环上构成有限生成模。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {R : Type u} [CommRing R] [IsNoetherianRing R]

theorem Projective.ProjectivePresentations.ProjectivePresentation.amplePowerSections_finite
    {X : Over (Spec (.of R))} (P : Projective.ProjectivePresentations.ProjectivePresentation X) (d : ℕ) :
    Module.Finite R ((Coefficient.GlobalSectionsFunctor.schemeGlobalSectionsFunctor X.hom).obj
      (P.ampleLineBundle.tensorPower d).sheaf) :=
  RelativeProjective.TwistingSectionsFinite.relativeEmbedding_twistingPowerSections_finite_noetherian P.embedding d

theorem Chow.Modification.ChowModification.Model.amplePowerSections_finite
    {X : Scheme.{u}} {f : X ⟶ Spec (.of R)} (D : Chow.Modification.ChowModification.Model f) (d : ℕ) :
    Module.Finite R ((Coefficient.GlobalSectionsFunctor.schemeGlobalSectionsFunctor (D.projection ≫ f)).obj
      (D.ampleLineBundle.tensorPower d).sheaf) :=
  D.projectivePresentation.amplePowerSections_finite d

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
