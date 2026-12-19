import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ClosedFppfCovers
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Picard.LocalIsomorphisms
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 闭点处的皮卡尔类 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ClosedPicardClasses

noncomputable section

/-! 在代数闭域值点处，相对皮卡尔类相等就等价于实际的线丛类相等。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {S : Scheme.{u}} {K : Type u} [Field K] [IsAlgClosed K]

theorem toRelativePicard_injective_at_algClosed (X : Over S) (s : Spec (.of K) ⟶ S) :
    Function.Injective ((Picard.PicardSheaf.toRelativePicard X).app (.op (Over.mk s))) := by
  intro q r h
  apply (Presheaf.equalizerSieve_eq_top_iff (F := Picard.PicardSheaf.relativePicardPresheaf X)
    (X := .op (Over.mk s)) q r).mp
  exact ClosedFppfCovers.algClosed_over_fppf_cover_eq_top s _
    (Presheaf.equalizerSieve_mem (Scheme.fppfTopology.over S)
      (toSheafify (Scheme.fppfTopology.over S) (Picard.PicardSheaf.relativePicardPresheaf X)) q r h)

theorem picard_bundle_iso_of_class_eq_at_algClosed (X : Over S) (s : Spec (.of K) ⟶ S)
    (L M : Line.Bundles.LineBundle ((Picard.PicardSheaf.familySchemeFunctor X).obj (Over.mk s)))
    (h : (Picard.PicardSheaf.toRelativePicard X).app (.op (Over.mk s)) (Line.Bundles.LineBundle.classOf L) =
      (Picard.PicardSheaf.toRelativePicard X).app (.op (Over.mk s)) (Line.Bundles.LineBundle.classOf M)) :
    Nonempty (L.sheaf ≅ M.sheaf) :=
  Quotient.exact (toRelativePicard_injective_at_algClosed X s h)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ClosedPicardClasses
