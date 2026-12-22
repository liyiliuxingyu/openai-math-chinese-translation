import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Picard.PicardSheaf
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 基变换 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Picard.BaseChange

noncomputable section

/-!
相对 Picard 层与任意基变换交换。证明使用典范的纤维积同构
以及层化与限制到切片景
之间的相容性。
-/

open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.Limits
open _root_.CategoryTheory.MonoidalCategory

universe u

variable {S S' : Scheme.{u}}

/-- 在 `S'` 上的测试概形之上，总族的两种描述。 -/
def familyBaseChangeIso (X : Over S) (f : S' ⟶ S) (T : Over S') :
    pullback T.hom (pullback.snd X.hom f) ≅ pullback (T.hom ≫ f) X.hom :=
  pullbackSymmetry T.hom (pullback.snd X.hom f) ≪≫
    pullbackLeftPullbackSndIso X.hom f T.hom ≪≫
      pullbackSymmetry X.hom (T.hom ≫ f)

@[reassoc (attr := simp)]
theorem familyBaseChangeIso_hom_fst (X : Over S) (f : S' ⟶ S) (T : Over S') :
    (familyBaseChangeIso X f T).hom ≫ pullback.fst (T.hom ≫ f) X.hom =
      pullback.fst T.hom (pullback.snd X.hom f) := by
  simp [familyBaseChangeIso]

@[reassoc (attr := simp)]
theorem familyBaseChangeIso_hom_snd (X : Over S) (f : S' ⟶ S) (T : Over S') :
    (familyBaseChangeIso X f T).hom ≫ pullback.snd (T.hom ≫ f) X.hom =
      pullback.snd T.hom (pullback.snd X.hom f) ≫ pullback.fst X.hom f := by
  simp [familyBaseChangeIso]

/-- 纤维积的认同关于测试概形是自然的。 -/
def familyBaseChangeNatIso (X : Over S) (f : S' ⟶ S) :
    PicardSheaf.familySchemeFunctor ((Over.pullback f).obj X) ≅
      Over.map f ⋙ PicardSheaf.familySchemeFunctor X :=
  NatIso.ofComponents (familyBaseChangeIso X f) (by
    intro T U a
    apply pullback.hom_ext
    · change ((a ▷ (Over.pullback f).obj X).left ≫ (familyBaseChangeIso X f U).hom) ≫
        pullback.fst (U.hom ≫ f) X.hom =
        ((familyBaseChangeIso X f T).hom ≫ ((Over.map f).map a ▷ X).left) ≫
          pullback.fst (U.hom ≫ f) X.hom
      simp only [Over.whiskerRight_left, Category.assoc, familyBaseChangeIso_hom_fst,
        pullback.map, pullback.lift_fst, familyBaseChangeIso_hom_fst_assoc,
        Over.pullback_obj_hom, Over.map_obj_hom, Over.map_map_left]
    · change ((a ▷ (Over.pullback f).obj X).left ≫ (familyBaseChangeIso X f U).hom) ≫
        pullback.snd (U.hom ≫ f) X.hom =
        ((familyBaseChangeIso X f T).hom ≫ ((Over.map f).map a ▷ X).left) ≫
          pullback.snd (U.hom ≫ f) X.hom
      simp only [Over.whiskerRight_left, Category.assoc, familyBaseChangeIso_hom_snd,
        pullback.map, pullback.lift_snd, Category.comp_id, pullback.lift_snd_assoc,
        Over.pullback_obj_hom, Over.map_obj_hom])

/-- 基变换后族上的线丛类组成限制所得的预层。 -/
def relativePicardPresheafBaseChangeIso (X : Over S) (f : S' ⟶ S) :
    PicardSheaf.relativePicardPresheaf ((Over.pullback f).obj X) ≅
      (Over.map f).op ⋙ PicardSheaf.relativePicardPresheaf X :=
  Functor.isoWhiskerRight (NatIso.op (familyBaseChangeNatIso X f)).symm
    Line.Bundles.lineBundleClassFunctor

/-- fppf Picard 层与任意基变换相容。 -/
def relativePicardSheafBaseChangeIso (X : Over S) (f : S' ⟶ S) :
    PicardSheaf.relativePicardSheaf ((Over.pullback f).obj X) ≅
      (Scheme.fppfTopology.overMapPullback (Type (u + 1)) f).obj (PicardSheaf.relativePicardSheaf X) :=
  (presheafToSheaf (Scheme.fppfTopology.over S') (Type (u + 1))).mapIso
      (relativePicardPresheafBaseChangeIso X f) ≪≫
    ((Over.map f).pushforwardContinuousSheafificationCompatibility (Type (u + 1))
      (Scheme.fppfTopology.over S') (Scheme.fppfTopology.over S)).app
        (PicardSheaf.relativePicardPresheaf X)

@[simp]
theorem relativePicardPresheafBaseChangeIso_hom_app (X : Over S) (f : S' ⟶ S)
    (T : Over S') (q : (PicardSheaf.relativePicardPresheaf ((Over.pullback f).obj X)).obj (.op T)) :
    (relativePicardPresheafBaseChangeIso X f).hom.app (.op T) q =
      Line.Bundles.LineBundle.pullbackClass (familyBaseChangeIso X f T).inv q := rfl

@[simp]
theorem relativePicardPresheafBaseChangeIso_inv_app (X : Over S) (f : S' ⟶ S)
    (T : Over S') (q : (PicardSheaf.relativePicardPresheaf X).obj (.op ((Over.map f).obj T))) :
    (relativePicardPresheafBaseChangeIso X f).inv.app (.op T) q =
      Line.Bundles.LineBundle.pullbackClass (familyBaseChangeIso X f T).hom q := rfl

/-- 在层化之前，就实际的线丛类而言，层的比较映射
同拉回的比较映射一致。 -/
theorem toRelativePicard_baseChange (X : Over S) (f : S' ⟶ S) :
    PicardSheaf.toRelativePicard ((Over.pullback f).obj X) ≫
        (relativePicardSheafBaseChangeIso X f).hom.hom =
      (relativePicardPresheafBaseChangeIso X f).hom ≫
        Functor.whiskerLeft (Over.map f).op (PicardSheaf.toRelativePicard X) := by
  change toSheafify (Scheme.fppfTopology.over S') _ ≫
      (sheafifyMap (Scheme.fppfTopology.over S')
          (relativePicardPresheafBaseChangeIso X f).hom ≫
        (((Over.map f).pushforwardContinuousSheafificationCompatibility (Type (u + 1))
          (Scheme.fppfTopology.over S') (Scheme.fppfTopology.over S)).hom.app
            (PicardSheaf.relativePicardPresheaf X)).hom) = _
  rw [← Category.assoc, ← toSheafify_naturality, Category.assoc,
    (Over.map f).toSheafify_pullbackSheafificationCompatibility]
  rfl

/-- 逐元素表述 Picard 层的比较映射与线丛的相容性。 -/
theorem toRelativePicard_baseChange_apply (X : Over S) (f : S' ⟶ S) (T : Over S')
    (q : (PicardSheaf.relativePicardPresheaf ((Over.pullback f).obj X)).obj (.op T)) :
    (relativePicardSheafBaseChangeIso X f).hom.hom.app (.op T)
        ((PicardSheaf.toRelativePicard ((Over.pullback f).obj X)).app (.op T) q) =
      (PicardSheaf.toRelativePicard X).app (.op ((Over.map f).obj T))
        (Line.Bundles.LineBundle.pullbackClass (familyBaseChangeIso X f T).inv q) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (toRelativePicard_baseChange X f) (.op T)) q

/-- 基变换将平凡的相对 Picard 类映到平凡类。 -/
theorem trivialPicardClass_baseChange (X : Over S) (f : S' ⟶ S) (T : Over S') :
    (relativePicardSheafBaseChangeIso X f).hom.hom.app (.op T)
        (PicardSheaf.trivialPicardClass ((Over.pullback f).obj X) T) =
      PicardSheaf.trivialPicardClass X ((Over.map f).obj T) := by
  exact (toRelativePicard_baseChange_apply X f T
    (Line.Bundles.LineBundle.trivialClass _)).trans
      (congrArg (fun q : (PicardSheaf.relativePicardPresheaf X).obj (.op ((Over.map f).obj T)) =>
        (PicardSheaf.toRelativePicard X).app (.op ((Over.map f).obj T)) q)
        (Line.Bundles.LineBundle.pullbackClass_trivial (familyBaseChangeIso X f T).inv))

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Picard.BaseChange
