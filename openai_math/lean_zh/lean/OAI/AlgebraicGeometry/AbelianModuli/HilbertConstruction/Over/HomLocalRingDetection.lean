import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Local.RingPullbackMapDetection
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Pullback.Comparisons
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 用局部环检验态射 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Over.HomLocalRingDetection

noncomputable section

/-! 对所有取值于局部环的点作基变换，即可检验任意基底上的相对态射。 -/
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
universe u

theorem overHom_eq_of_allLocalRingPullbacks {S : Scheme.{u}} {X Y : Over S}
    (f g : X ⟶ Y)
    (h : ∀ (R : Type u) [CommRing R] [IsLocalRing R] (b : Spec (.of R) ⟶ S),
      (Over.pullback b).map f = (Over.pullback b).map g) : f = g := by
  apply Over.OverMorphism.ext
  apply Local.RingPullbackMapDetection.schemeMap_eq_of_localRingPullbacks X.hom
  intro R _ _ b
  exact (Pullback.Comparisons.overPullback_map_left_fst f b).symm.trans
    ((congrArg (fun q : (Over.pullback b).obj X ⟶ (Over.pullback b).obj Y =>
      q.left ≫ pullback.fst Y.hom b) (h R b)).trans (Pullback.Comparisons.overPullback_map_left_fst g b))

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Over.HomLocalRingDetection
