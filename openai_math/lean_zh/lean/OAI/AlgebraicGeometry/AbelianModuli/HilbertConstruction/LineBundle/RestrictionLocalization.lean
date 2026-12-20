import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.OpenLineBundleLocalization
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.OpenPullback.Localization
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 限制与局部化 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LineBundle.RestrictionLocalization

noncomputable section

/-! 在基底的每个主仿射开集上，线丛的通常整体截面限制映射就是局部化映射。 -/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry

universe u

theorem lineBundle_restriction_localizes_on_base_basicOpen
    {X S : Scheme.{u}} [IsAffine S] [CompactSpace X]
    [IsAffineHom (pullback.diagonal (terminal.from X))]
    (f : X ⟶ S) (L : Line.Bundles.LineBundle X) (r : Γ(S, ⊤)) :
    IsLocalizedModule.Away r
      ((Coefficient.ModulePresheaf.coefficientModulePresheaf f.appTop.hom L.sheaf).map (f ⁻¹ᵁ S.basicOpen r).leTop.op).hom := by
  have := OpenLineBundleLocalization.lineBundle_sections_localize_on_base_basicOpen f L r
  exact OpenPullback.Localization.openPullback_localization_implies_restriction f.appTop.hom L.sheaf
    (f ⁻¹ᵁ S.basicOpen r) (Submonoid.powers r)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LineBundle.RestrictionLocalization
