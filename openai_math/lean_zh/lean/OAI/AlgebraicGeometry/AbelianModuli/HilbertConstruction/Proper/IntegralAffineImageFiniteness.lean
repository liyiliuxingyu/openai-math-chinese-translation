import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Proper.LineBundleSectionFiniteness
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.SpecGlobalSectionIdentities
import Mathlib.AlgebraicGeometry.Noetherian
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 整概形到仿射概形的直像的有限性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Proper.IntegralAffineImageFiniteness

noncomputable section

/-! 对从整概形到诺特仿射概形的固有态射，线丛直像的整体截面模有限生成。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme.Modules

universe u

theorem proper_integral_affine_directImage_sections_finite
    {X S : Scheme.{u}} [IsIntegral X] [IsAffine S] [IsLocallyNoetherian S]
    (f : X ⟶ S) [IsProper f] (L : Line.Bundles.LineBundle X) :
    Module.Finite Γ(S, ⊤) Γ((pushforward f).obj L.sheaf, ⊤) := by
  have : IsNoetherianRing Γ(S, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top S⟩
  have : Module.Finite Γ(S, ⊤)
      ((Coefficient.GlobalSectionsFunctor.schemeGlobalSectionsFunctor (f ≫ S.toSpecΓ)).obj L.sheaf) :=
    LineBundleSectionFiniteness.proper_integral_lineBundle_sections_finite (f ≫ S.toSpecΓ) L
  exact Module.Finite.equiv
    ((Coefficient.GlobalSectionsPushforward.schemeGlobalSectionsPushforwardIso f S.toSpecΓ L.sheaf).symm.trans
      (SpecGlobalSectionIdentities.schemeGlobalSectionsToSpecIso ((pushforward f).obj L.sheaf)))

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Proper.IntegralAffineImageFiniteness
