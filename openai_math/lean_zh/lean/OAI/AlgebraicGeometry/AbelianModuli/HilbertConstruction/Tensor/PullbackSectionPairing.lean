import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Tensor.PullbackComparison
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 拉回与截面配对 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Tensor.PullbackSectionPairing

noncomputable section

/-! 任意拉回下的张量比较映射把截面配对结果的实际拉回映到两个拉回截面的配对。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
universe u

variable {X Y : Scheme.{u}}

theorem tensorPullbackComparison_pairing (f : X ⟶ Y) (M N : Y.Modules)
    (U : Y.Opens) (m : Γ(M, U)) (n : Γ(N, U)) :
    (PullbackComparison.tensorPullbackComparison f M N).app (f ⁻¹ᵁ U)
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (ProductSheaf.tensorModule M N)).app U
        ((Bifunctor.tensorBilinear M N).app U m n)) =
      (Bifunctor.tensorBilinear ((Scheme.Modules.pullback f).obj M) ((Scheme.Modules.pullback f).obj N)).app
        (f ⁻¹ᵁ U) (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app U m)
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N).app U n) := by
  have h := PullbackComparison.tensorPullbackComparison_spec f M N
  rw [← Bifunctor.tensorBilinear_postcomp, (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv_unit] at h
  exact congrArg
    (fun β : Bilinear.Sheaves.SheafBilinearMap M N ((Scheme.Modules.pushforward f).obj
      (ProductSheaf.tensorModule ((Scheme.Modules.pullback f).obj M) ((Scheme.Modules.pullback f).obj N))) =>
        β.app U m n) h

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Tensor.PullbackSectionPairing
