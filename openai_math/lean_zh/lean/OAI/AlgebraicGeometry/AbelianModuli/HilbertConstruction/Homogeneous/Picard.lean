import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Abelian.Schemes
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Picard.PicardSheaf
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # Picard 层 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-!
阿贝尔概形的相对 Picard 层中的平移不变类。
平移不变性在相对 Picard 层中施加，因而不会把从
测试底概形拉回的线丛误认为非平凡的相对数据。
-/

open _root_.CategoryTheory _root_.AlgebraicGeometry
open _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.CartesianMonoidalCategory
open scoped _root_.CategoryTheory.MonObj

universe u

variable {g : ℕ} {S : Scheme.{u}}

/-- 按一个测试概形值点平移，同时固定测试概形的坐标。 -/
def Abelian.Schemes.AbelianScheme.translation (A : Abelian.Schemes.AbelianScheme g S) {T : Over S} (a : T ⟶ A.scheme) :
    T ⊗ A.scheme ⟶ T ⊗ A.scheme :=
  lift (fst T A.scheme) ((fst T A.scheme ≫ a) * snd T A.scheme)

@[simp]
theorem Abelian.Schemes.AbelianScheme.translation_fst (A : Abelian.Schemes.AbelianScheme g S) {T : Over S} (a : T ⟶ A.scheme) :
    A.translation a ≫ fst T A.scheme = fst T A.scheme := by
  simp [Abelian.Schemes.AbelianScheme.translation]

@[simp]
theorem Abelian.Schemes.AbelianScheme.translation_snd (A : Abelian.Schemes.AbelianScheme g S) {T : Over S} (a : T ⟶ A.scheme) :
    A.translation a ≫ snd T A.scheme = (fst T A.scheme ≫ a) * snd T A.scheme := by
  simp [Abelian.Schemes.AbelianScheme.translation]

@[simp]
theorem Abelian.Schemes.AbelianScheme.translation_one (A : Abelian.Schemes.AbelianScheme g S) (T : Over S) :
    A.translation (1 : T ⟶ A.scheme) = 𝟙 (T ⊗ A.scheme) := by
  simp [Abelian.Schemes.AbelianScheme.translation]

/-- 若对一个线丛类作任意基变换后再作任意平移，所得的
相对 Picard 类总与平移前相同，就称该线丛类为齐性类。 -/
def Abelian.Schemes.AbelianScheme.IsHomogeneousPicardClass (A : Abelian.Schemes.AbelianScheme g S) (T : Over S)
    (q : (Picard.PicardSheaf.relativePicardPresheaf A.scheme).obj (.op T)) : Prop :=
  ∀ (U : Over S) (f : U ⟶ T) (a : U ⟶ A.scheme),
    (Picard.PicardSheaf.toRelativePicard A.scheme).app (.op U)
        (Line.Bundles.LineBundle.pullbackClass (A.translation a).left
          ((Picard.PicardSheaf.relativePicardPresheaf A.scheme).map f.op q)) =
      (Picard.PicardSheaf.toRelativePicard A.scheme).app (.op U)
        ((Picard.PicardSheaf.relativePicardPresheaf A.scheme).map f.op q)

theorem Abelian.Schemes.AbelianScheme.IsHomogeneousPicardClass.pullback (A : Abelian.Schemes.AbelianScheme g S)
    {T U : Over S} {q : (Picard.PicardSheaf.relativePicardPresheaf A.scheme).obj (.op T)}
    (hq : A.IsHomogeneousPicardClass T q) (f : U ⟶ T) :
    A.IsHomogeneousPicardClass U ((Picard.PicardSheaf.relativePicardPresheaf A.scheme).map f.op q) := by
  intro V h a
  simpa only [op_comp, Functor.map_comp_apply] using hq V (h ≫ f) a

/-- 平凡线丛给出齐性的相对 Picard 类。 -/
theorem Abelian.Schemes.AbelianScheme.trivialClass_homogeneous (A : Abelian.Schemes.AbelianScheme g S) (T : Over S) :
    A.IsHomogeneousPicardClass T
      (Line.Bundles.LineBundle.trivialClass ((Picard.PicardSheaf.familySchemeFunctor A.scheme).obj T)) := by
  intro U f a
  apply congrArg (fun q : (Picard.PicardSheaf.relativePicardPresheaf A.scheme).obj (.op U) =>
    (Picard.PicardSheaf.toRelativePicard A.scheme).app (.op U) q)
  have h := Line.Bundles.LineBundle.pullbackClass_trivial ((Picard.PicardSheaf.familySchemeFunctor A.scheme).map f)
  exact (congrArg (Line.Bundles.LineBundle.pullbackClass (A.translation a).left) h).trans
    ((Line.Bundles.LineBundle.pullbackClass_trivial (A.translation a).left).trans h.symm)

/-- 齐性线丛类构成的预层。 -/
def Abelian.Schemes.AbelianScheme.homogeneousPicardPresheaf (A : Abelian.Schemes.AbelianScheme g S) :
    (Over S)ᵒᵖ ⥤ Type (u + 1) where
  obj T := {q : (Picard.PicardSheaf.relativePicardPresheaf A.scheme).obj T //
    A.IsHomogeneousPicardClass T.unop q}
  map f := TypeCat.ofHom fun q =>
    ⟨(Picard.PicardSheaf.relativePicardPresheaf A.scheme).map f q.val, q.property.pullback A f.unop⟩
  map_id T := by
    apply ConcreteCategory.ext_apply
    intro q
    apply Subtype.ext
    exact (Picard.PicardSheaf.relativePicardPresheaf A.scheme).map_id_apply T q.val
  map_comp f h := by
    apply ConcreteCategory.ext_apply
    intro q
    apply Subtype.ext
    exact (Picard.PicardSheaf.relativePicardPresheaf A.scheme).map_comp_apply f h q.val

/-- 遗忘齐性条件。 -/
def Abelian.Schemes.AbelianScheme.homogeneousPicardInclusion (A : Abelian.Schemes.AbelianScheme g S) :
    A.homogeneousPicardPresheaf ⟶ Picard.PicardSheaf.relativePicardPresheaf A.scheme where
  app _ := TypeCat.ofHom Subtype.val
  naturality {T U} f := by
    apply ConcreteCategory.ext_apply
    intro q
    rfl

/-- 齐性线丛类构成的 fppf 层。 -/
def Abelian.Schemes.AbelianScheme.homogeneousPicardSheaf (A : Abelian.Schemes.AbelianScheme g S) :
    Sheaf (Scheme.fppfTopology.over S) (Type (u + 1)) :=
  (presheafToSheaf (Scheme.fppfTopology.over S) (Type (u + 1))).obj
    A.homogeneousPicardPresheaf

/-- 齐性 Picard 层的单位元截面。 -/
def Abelian.Schemes.AbelianScheme.trivialHomogeneousPicardClass (A : Abelian.Schemes.AbelianScheme g S) (T : Over S) :
    A.homogeneousPicardSheaf.obj.obj (.op T) :=
  (toSheafify (Scheme.fppfTopology.over S) A.homogeneousPicardPresheaf).app (.op T)
    ⟨Line.Bundles.LineBundle.trivialClass ((Picard.PicardSheaf.familySchemeFunctor A.scheme).obj T),
      A.trivialClass_homogeneous T⟩

/-- 齐性 Picard 层典范地映入完整的 Picard 层。 -/
def Abelian.Schemes.AbelianScheme.homogeneousPicardSheafInclusion (A : Abelian.Schemes.AbelianScheme g S) :
    A.homogeneousPicardSheaf ⟶ Picard.PicardSheaf.relativePicardSheaf A.scheme :=
  (presheafToSheaf (Scheme.fppfTopology.over S) (Type (u + 1))).map
    A.homogeneousPicardInclusion

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
