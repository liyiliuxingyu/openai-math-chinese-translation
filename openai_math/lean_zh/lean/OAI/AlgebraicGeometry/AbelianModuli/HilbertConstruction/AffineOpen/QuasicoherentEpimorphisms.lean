import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.QuasicoherentEpimorphisms
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 拟凝聚层的满态射 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.AffineOpen.QuasicoherentEpimorphisms

noncomputable section

/-! 拟凝聚层的满态射在每个仿射开集的截面上都是满射。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme.Modules

universe u

theorem affineOpen_quasicoherent_surjective_of_epi {X : Scheme.{u}}
    {M N : X.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent]
    (f : M ⟶ N) [Epi f] (U : X.Opens) (hU : IsAffineOpen U) :
    Function.Surjective (f.app U) := by
  have : IsAffine U.toScheme := hU
  have hs : Function.Surjective (f.app (U.ι ''ᵁ (⊤ : U.toScheme.Opens))) :=
    Affine.QuasicoherentEpimorphisms.quasicoherent_affine_surjective_of_epi ((restrictFunctor U.ι).map f)
  rw [U.ι_image_top] at hs
  exact hs

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.AffineOpen.QuasicoherentEpimorphisms
