import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Picard.ClassIsoDescent
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.BaseChangedSectionConstants
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 相对 Picard 类的单射性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.RelativePicardInjectivity

noncomputable section

/-! 对局部诺特基底上带基点的固有光滑且几何连通的射影族，在任意测试概形上，归一化线丛的相对 Picard 类相等就给出实际的同构。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {S : Scheme.{u}} [IsLocallyNoetherian S]
variable (P : Over S) [IsProper P.hom] [Smooth P.hom] [GeometricallyConnected P.hom]
variable (Q : ProjectivePresentations.ProjectivePresentation P) (x : S ⟶ P.left) (hx : x ≫ P.hom = 𝟙 _)
variable (T : Over S) (L M : Line.Bundles.LineBundle ((Picard.PicardSheaf.familySchemeFunctor P).obj T))
variable (y : T.left ⟶ (Picard.PicardSheaf.familySchemeFunctor P).obj T)
variable (hy : y ≫ Limits.pullback.fst T.hom P.hom = 𝟙 _)
variable (b : (Scheme.Modules.pullback y).obj L.sheaf ≅ (Scheme.Modules.pullback y).obj M.sheaf)

include Q x hx hy b in
theorem projective_bundleIso_of_relativePicard_eq
    (h : (Picard.PicardSheaf.toRelativePicard P).app (.op T) (Line.Bundles.LineBundle.classOf L) =
      (Picard.PicardSheaf.toRelativePicard P).app (.op T) (Line.Bundles.LineBundle.classOf M)) :
    Nonempty (L.sheaf ≅ M.sheaf) :=
  Picard.ClassIsoDescent.bundleIso_of_relativePicard_eq P T L M y hy b
    (BaseChangedSectionConstants.projectivePresentation_iteratedBaseChangeSection_bijective Q x hx
      (IsPullback.of_hasPullback T.hom P.hom).flip y hy) h

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.RelativePicardInjectivity
