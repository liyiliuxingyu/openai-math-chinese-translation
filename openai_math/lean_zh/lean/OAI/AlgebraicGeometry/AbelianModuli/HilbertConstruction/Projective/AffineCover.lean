import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.AffineProjective.Charts
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 仿射覆盖 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.AffineCover

noncomputable section

/-! 基底的一个仿射覆盖上各标准射影空间覆盖相对射影空间。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

def projectiveAffineOpenCover {S : Scheme.{u}} (C : S.AffineOpenCover) (n : ℕ) :
    (ProjectivePresentations.projectiveSpaceOver S n).left.OpenCover :=
  Scheme.Cover.copy (C.openCover.pullback₁ (ProjectivePresentations.projectiveSpaceOver S n).hom) C.I₀
    (fun i => (ProjectivePresentations.affineProjectiveSpace (C.X i) n).left)
    (fun i => AffineProjective.Charts.affineProjectiveChartMap (C.f i) n) (Equiv.refl _)
    (fun i => (AffineProjective.Charts.affineProjectiveChartMap_isPullback (C.f i) n).isoPullback)
    (fun i => (AffineProjective.Charts.affineProjectiveChartMap_isPullback (C.f i) n).isoPullback_hom_fst.symm)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.AffineCover
