import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Picard.BaseChange
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Homogeneous.Picard
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Level.BaseChange
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 平移与基变换 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 平移及其与纤维积比较映射的相容性。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.Limits
open _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.CartesianMonoidalCategory
open scoped _root_.CategoryTheory.MonObj _root_.CategoryTheory.Obj

universe u

variable {g : ℕ} {S S' : Scheme.{u}}

/-- 总族的比较映射是原基底上的同构。 -/
def TranslationBaseChange.familyBaseChangeOverIso (X : Over S) (f : S' ⟶ S) (T : Over S') :
    (Over.map f).obj (T ⊗ (Over.pullback f).obj X) ≅ (Over.map f).obj T ⊗ X :=
  Over.isoMk (Picard.BaseChange.familyBaseChangeIso X f T) (by
    change (Picard.BaseChange.familyBaseChangeIso X f T).hom ≫
      (pullback.fst (T.hom ≫ f) X.hom ≫ (T.hom ≫ f)) =
        (pullback.fst T.hom (pullback.snd X.hom f) ≫ T.hom) ≫ f
    rw [Picard.BaseChange.familyBaseChangeIso_hom_fst_assoc, Category.assoc])

@[reassoc (attr := simp)]
theorem TranslationBaseChange.familyBaseChangeOverIso_hom_fst (X : Over S) (f : S' ⟶ S) (T : Over S') :
    (TranslationBaseChange.familyBaseChangeOverIso X f T).hom ≫ fst ((Over.map f).obj T) X =
      (Over.map f).map (fst T ((Over.pullback f).obj X)) := by
  apply Over.OverMorphism.ext
  exact Picard.BaseChange.familyBaseChangeIso_hom_fst X f T

/-- 以带阿贝尔概形结构的拉回为源的总族比较映射。 -/
def Abelian.Schemes.AbelianScheme.baseChangeFamilyIso (A : Abelian.Schemes.AbelianScheme g S) (f : S' ⟶ S) (T : Over S') :
    (Over.map f).obj (T ⊗ (A.pullback f).scheme) ≅ (Over.map f).obj T ⊗ A.scheme :=
  TranslationBaseChange.familyBaseChangeOverIso A.scheme f T

@[reassoc (attr := simp)]
theorem Abelian.Schemes.AbelianScheme.baseChangeFamilyIso_hom_fst (A : Abelian.Schemes.AbelianScheme g S) (f : S' ⟶ S) (T : Over S') :
    (A.baseChangeFamilyIso f T).hom ≫ fst ((Over.map f).obj T) A.scheme =
      (Over.map f).map (fst T (A.pullback f).scheme) :=
  TranslationBaseChange.familyBaseChangeOverIso_hom_fst A.scheme f T

/-- 依次作两次平移等于按这两个点的乘积作平移。 -/
theorem Abelian.Schemes.AbelianScheme.translation_comp (A : Abelian.Schemes.AbelianScheme g S) {T : Over S}
    (a b : T ⟶ A.scheme) : A.translation a ≫ A.translation b = A.translation (a * b) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · simp only [Category.assoc, Abelian.Schemes.AbelianScheme.translation_snd, MonObj.comp_mul]
    rw [← Category.assoc, Abelian.Schemes.AbelianScheme.translation_fst]
    simp only [mul_left_comm, mul_assoc]

/-- 每个平移都是同构，其逆映射为按逆元点作的平移。 -/
def Abelian.Schemes.AbelianScheme.translationIso (A : Abelian.Schemes.AbelianScheme g S) {T : Over S} (a : T ⟶ A.scheme) :
    T ⊗ A.scheme ≅ T ⊗ A.scheme where
  hom := A.translation a
  inv := A.translation a⁻¹
  hom_inv_id := by rw [Abelian.Schemes.AbelianScheme.translation_comp, mul_inv_cancel, Abelian.Schemes.AbelianScheme.translation_one]
  inv_hom_id := by rw [Abelian.Schemes.AbelianScheme.translation_comp, inv_mul_cancel, Abelian.Schemes.AbelianScheme.translation_one]

/-- 基变换的点集等价关于测试概形态射的自然性。 -/
theorem Abelian.Schemes.AbelianScheme.baseChangePointsEquiv_precomp (A : Abelian.Schemes.AbelianScheme g S) (f : S' ⟶ S)
    {T U : Over S'} (a : T ⟶ U) (x : (A.pullback f).Points U) :
    A.baseChangePointsEquiv f T (a ≫ x) =
      (Over.map f).map a ≫ A.baseChangePointsEquiv f U x := by
  apply Over.OverMorphism.ext
  exact Category.assoc _ _ _

@[reassoc (attr := simp)]
theorem Abelian.Schemes.AbelianScheme.baseChangeFamilyIso_hom_snd (A : Abelian.Schemes.AbelianScheme g S) (f : S' ⟶ S)
    (T : Over S') :
    (A.baseChangeFamilyIso f T).hom ≫ snd ((Over.map f).obj T) A.scheme =
      A.baseChangePointsEquiv f (T ⊗ (A.pullback f).scheme) (snd T (A.pullback f).scheme) := by
  apply Over.OverMorphism.ext
  exact Picard.BaseChange.familyBaseChangeIso_hom_snd A.scheme f T

/-- 纤维积比较映射使基变换前后
的平移相互对应。 -/
theorem Abelian.Schemes.AbelianScheme.translation_baseChange (A : Abelian.Schemes.AbelianScheme g S) (f : S' ⟶ S) (T : Over S')
    (a : T ⟶ (A.pullback f).scheme) :
    (Over.map f).map ((A.pullback f).translation a) ≫
        (A.baseChangeFamilyIso f T).hom =
      (A.baseChangeFamilyIso f T).hom ≫
        A.translation (A.baseChangePointsEquiv f T a) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, Abelian.Schemes.AbelianScheme.baseChangeFamilyIso_hom_fst, Abelian.Schemes.AbelianScheme.translation_fst,
      ← Functor.map_comp]
  · calc
      _ = A.baseChangePointsEquiv f (T ⊗ (A.pullback f).scheme)
          ((A.pullback f).translation a ≫ snd T (A.pullback f).scheme) := by
        rw [Category.assoc, Abelian.Schemes.AbelianScheme.baseChangeFamilyIso_hom_snd,
          ← Abelian.Schemes.AbelianScheme.baseChangePointsEquiv_precomp]
      _ = A.baseChangePointsEquiv f (T ⊗ (A.pullback f).scheme)
          ((fst T (A.pullback f).scheme ≫ a) * snd T (A.pullback f).scheme) := by
        rw [Abelian.Schemes.AbelianScheme.translation_snd]
      _ = A.baseChangePointsEquiv f (T ⊗ (A.pullback f).scheme)
            (fst T (A.pullback f).scheme ≫ a) *
          A.baseChangePointsEquiv f (T ⊗ (A.pullback f).scheme)
            (snd T (A.pullback f).scheme) :=
        (A.baseChangePointsMulEquiv f _).map_mul _ _
      _ = _ := by
        rw [Abelian.Schemes.AbelianScheme.baseChangePointsEquiv_precomp]
        simp only [Category.assoc, Abelian.Schemes.AbelianScheme.translation_snd, MonObj.comp_mul,
          Abelian.Schemes.AbelianScheme.baseChangeFamilyIso_hom_fst_assoc, Abelian.Schemes.AbelianScheme.baseChangeFamilyIso_hom_snd]

/-- 在底层总概形上也有同样的相容性。 -/
theorem Abelian.Schemes.AbelianScheme.translation_baseChange_left (A : Abelian.Schemes.AbelianScheme g S) (f : S' ⟶ S) (T : Over S')
    (a : T ⟶ (A.pullback f).scheme) :
    ((A.pullback f).translation a).left ≫ (Picard.BaseChange.familyBaseChangeIso A.scheme f T).hom =
      (Picard.BaseChange.familyBaseChangeIso A.scheme f T).hom ≫
        (A.translation (A.baseChangePointsEquiv f T a)).left :=
  congrArg (fun h => h.left) (A.translation_baseChange f T a)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
