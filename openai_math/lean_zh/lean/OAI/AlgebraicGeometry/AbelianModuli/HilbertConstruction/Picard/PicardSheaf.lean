import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Line.Bundles
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.Sites.Over
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # Picard 层 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Picard.PicardSheaf

noncomputable section

/-!
取值于集合的底层相对 Picard 层。它的预层把测试概形映到基变换后的族上
实际线丛的同构类所成的集合。经 fppf 层化可消去局部平凡的选择。
这一构造不预设任何表示概形，
也不预设任何存在性定理。
-/

open _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory _root_.AlgebraicGeometry

universe u

variable {S : Scheme.{u}}

/-- 随测试概形变化而得到的族的各个总空间。 -/
def familySchemeFunctor (X : Over S) : Over S ⥤ Scheme.{u} :=
  tensorRight X ⋙ Over.forget S

/-- 固定族作基变换后其上的线丛类。 -/
def relativePicardPresheaf (X : Over S) : (Over S)ᵒᵖ ⥤ Type (u + 1) :=
  (familySchemeFunctor X).op ⋙ Line.Bundles.lineBundleClassFunctor

/-- 相对 fppf Picard 层的底层集合层。 -/
def relativePicardSheaf (X : Over S) :
    Sheaf (Scheme.fppfTopology.over S) (Type (u + 1)) :=
  (presheafToSheaf (Scheme.fppfTopology.over S) (Type (u + 1))).obj
    (relativePicardPresheaf X)

/-- 从实际线丛类到 Picard 层的典范映射。 -/
def toRelativePicard (X : Over S) :
    relativePicardPresheaf X ⟶ (relativePicardSheaf X).obj :=
  toSheafify (Scheme.fppfTopology.over S) (relativePicardPresheaf X)

/-- Picard 层在测试概形 `T` 上的一个截面。 -/
abbrev PicardSections (X T : Over S) := (relativePicardSheaf X).obj.obj (.op T)

/-- 零类来自平凡线丛。 -/
def trivialPicardClass (X T : Over S) : PicardSections X T :=
  (toRelativePicard X).app (.op T)
    (Line.Bundles.LineBundle.trivialClass ((familySchemeFunctor X).obj T))

theorem toRelativePicard_naturality (X : Over S) {T U : Over S} (f : U ⟶ T)
    (q : (relativePicardPresheaf X).obj (.op T)) :
    (relativePicardSheaf X).obj.map f.op ((toRelativePicard X).app (.op T) q) =
      (toRelativePicard X).app (.op U) ((relativePicardPresheaf X).map f.op q) :=
  ((toRelativePicard X).naturality_apply f.op q).symm

@[simp]
theorem trivialPicardClass_naturality (X : Over S) {T U : Over S} (f : U ⟶ T) :
    (relativePicardSheaf X).obj.map f.op (trivialPicardClass X T) =
      trivialPicardClass X U := by
  exact (toRelativePicard_naturality X f
    (Line.Bundles.LineBundle.trivialClass ((familySchemeFunctor X).obj T))).trans
      (congrArg (fun q : (relativePicardPresheaf X).obj (.op U) =>
        (toRelativePicard X).app (.op U) q)
        (Line.Bundles.LineBundle.pullbackClass_trivial ((familySchemeFunctor X).map f)))

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Picard.PicardSheaf
