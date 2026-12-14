import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.QuasicoherentLocalization
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 拟凝聚模截面的延拓 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.QuasicoherentSectionExtension

noncomputable section

/-! 对于仿射概形上拟凝聚模的实际截面，在内在主开集上可清除分母，并可用幂来零化。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {X : Scheme.{u}} [IsAffine X] (M : X.Modules) [M.IsQuasicoherent]

theorem affine_quasicoherent_section_clear_denominator
    (f : Γ(X, ⊤)) (s : Γ(M, X.basicOpen f)) :
    ∃ (n : ℕ) (t : Γ(M, ⊤)),
      M.presheaf.map (X.basicOpen f).leTop.op t =
        X.presheaf.map (X.basicOpen f).leTop.op (f ^ n) • s := by
  have h := QuasicoherentLocalization.affine_quasicoherent_sections_localize M f
  obtain ⟨n, t, ht⟩ := h.surj _ _ s
  exact ⟨n, t, ht.symm⟩

theorem affine_quasicoherent_section_vanishing
    (f : Γ(X, ⊤)) (t : Γ(M, ⊤))
    (ht : M.presheaf.map (X.basicOpen f).leTop.op t = 0) :
    ∃ n : ℕ, f ^ n • t = 0 := by
  let a := ((Coefficient.ModulePresheaf.coefficientModulePresheaf (RingHom.id Γ(X, ⊤)) M).map
    (X.basicOpen f).leTop.op).hom
  have : IsLocalizedModule.Away f a := QuasicoherentLocalization.affine_quasicoherent_sections_localize M f
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalizedModule.eq_zero_iff (.powers f) a).mp ht
  refine ⟨n, ?_⟩
  change X.presheaf.map (homOfLE (show (⊤ : X.Opens) ≤ ⊤ from le_rfl)).op (f ^ n) • t = 0 at hn
  simpa using hn

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.QuasicoherentSectionExtension
