import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Global.QuasicoherentLocalization
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LocalizationRestrictScalars
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 拟凝聚截面的局部化 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Base.QuasicoherentLocalization

noncomputable section

/-! 拟凝聚层整体截面的局部化与任意基底系数映射相容。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry Opposite

universe u

theorem coefficientGlobalQuasicoherentSections_localize
    {X : Scheme.{u}} [X.IsSeparated] [CompactSpace X] {R : Type u} [CommRing R]
    (c : R →+* Γ(X, ⊤)) (M : X.Modules) [M.IsQuasicoherent] (r : R) :
    IsLocalizedModule.Away r
      ((Coefficient.ModulePresheaf.coefficientModulePresheaf c M).map (X.basicOpen (c r)).leTop.op).hom := by
  have := Global.QuasicoherentLocalization.globalQuasicoherentSections_localize M (c r)
  exact LocalizationRestrictScalars.coefficientSection_localization_restrictScalars c (RingHom.id Γ(X, ⊤)) M
    (X.basicOpen (c r)) r

theorem quasicoherent_restriction_localizes_on_base_basicOpen
    {X S : Scheme.{u}} [X.IsSeparated] [CompactSpace X]
    (f : X ⟶ S) (M : X.Modules) [M.IsQuasicoherent] (r : Γ(S, ⊤)) :
    IsLocalizedModule.Away r
      ((Coefficient.ModulePresheaf.coefficientModulePresheaf f.appTop.hom M).map (f ⁻¹ᵁ S.basicOpen r).leTop.op).hom := by
  have h := coefficientGlobalQuasicoherentSections_localize f.appTop.hom M r
  exact (congrArg (fun U : X.Opens ↦ IsLocalizedModule.Away r
    ((Coefficient.ModulePresheaf.coefficientModulePresheaf f.appTop.hom M).map U.leTop.op).hom)
      (f.preimage_basicOpen_top r)).mpr h

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Base.QuasicoherentLocalization
