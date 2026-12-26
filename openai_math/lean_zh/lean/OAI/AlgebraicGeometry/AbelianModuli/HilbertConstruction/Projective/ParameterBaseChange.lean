import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Cartesian.BaseChangeMap
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.RelativeProjective.BaseFunctoriality
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 参数的基变换 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.ParameterBaseChange

noncomputable section

/-! 射影空间之间的几何笛卡儿比较就是它们指定的相对射影基底映射。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {S : Scheme.{u}} {T M : Over S} (f : T ⟶ M) (n : ℕ)

theorem projectiveParameter_composite_isPullback :
    IsPullback (RelativeProjective.BaseMaps.relativeProjectiveBaseMap T.hom n) (ProjectivePresentations.projectiveSpaceOver T.left n).hom
      (ProjectivePresentations.projectiveSpaceOver S n).hom (f.left ≫ M.hom) := by
  rw [f.w]
  exact RelativeProjective.BaseMaps.relativeProjectiveBaseMap_isPullback T.hom n

theorem projectiveParameterBaseChangeMap_eq :
    Cartesian.BaseChangeMap.cartesianBaseChangeMap f.left M.hom (RelativeProjective.BaseMaps.relativeProjectiveBaseMap T.hom n) (RelativeProjective.BaseMaps.relativeProjectiveBaseMap M.hom n)
      (projectiveParameter_composite_isPullback f n) (RelativeProjective.BaseMaps.relativeProjectiveBaseMap_isPullback M.hom n) =
        RelativeProjective.BaseMaps.relativeProjectiveBaseMap f.left n := by
  symm
  apply Cartesian.BaseChangeMap.cartesianBaseChangeMap_unique
  · rw [← RelativeProjective.BaseFunctoriality.relativeProjectiveBaseMap_comp, f.w]
  · exact RelativeProjective.BaseMaps.relativeProjectiveBaseMap_over f.left n

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.ParameterBaseChange
