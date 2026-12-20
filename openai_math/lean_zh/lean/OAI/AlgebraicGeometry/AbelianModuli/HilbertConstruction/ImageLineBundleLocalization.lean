import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LineBundle.RestrictionLocalization
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Coefficient.PushforwardSections
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Localized.ModuleSquares
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 线丛直像的局部化 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ImageLineBundleLocalization

noncomputable section

/-! 线丛的直像预层本身在仿射目标的主开集上满足局部化性质。 -/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry

universe u

theorem lineBundle_directImage_sections_localize
    {X S : Scheme.{u}} [IsAffine S] [CompactSpace X]
    [IsAffineHom (pullback.diagonal (terminal.from X))]
    (f : X ⟶ S) (L : Line.Bundles.LineBundle X) (r : Γ(S, ⊤)) :
    IsLocalizedModule.Away r
      ((Coefficient.ModulePresheaf.coefficientModulePresheaf (RingHom.id Γ(S, ⊤))
        ((Scheme.Modules.pushforward f).obj L.sheaf)).map (S.basicOpen r).leTop.op).hom := by
  let c := RingHom.id Γ(S, ⊤)
  have h := LineBundle.RestrictionLocalization.lineBundle_restriction_localizes_on_base_basicOpen f L r
  exact (Localized.ModuleSquares.isLocalizedModule_iff_of_linearEquiv_square (Submonoid.powers r) _ _
    (Coefficient.PushforwardSections.coefficientPushforwardSectionEquiv f c L.sheaf ⊤)
    (Coefficient.PushforwardSections.coefficientPushforwardSectionEquiv f c L.sheaf (S.basicOpen r))
    (Coefficient.PushforwardSections.coefficientPushforwardSectionEquiv_naturality f c L.sheaf (S.basicOpen r).leTop)).mpr h

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ImageLineBundleLocalization
