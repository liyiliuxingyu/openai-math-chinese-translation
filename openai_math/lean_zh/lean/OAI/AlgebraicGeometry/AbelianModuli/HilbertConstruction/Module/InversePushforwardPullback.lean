import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Quasicoherent.IsoImage
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 沿逆态射的正像与拉回 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Module.InversePushforwardPullback

noncomputable section

/-! 沿概形同构的逆态射取正像，与沿原同构作实际的模拉回一致。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme.Modules
universe u

def moduleInversePushforwardPullbackIso {X Y : Scheme.{u}} (e : X ≅ Y) (M : Y.Modules) :
    (pushforward e.inv).obj M ≅ (pullback e.hom).obj M :=
  Quasicoherent.IsoImage.modulePushforwardRestrictInverseIso e.inv M ≪≫
    (restrictFunctorCongr (IsIso.inv_eq_of_hom_inv_id e.inv_hom_id)).app M ≪≫
    (restrictFunctorIsoPullback e.hom).app M

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Module.InversePushforwardPullback
