import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Closed.Families
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 基变换 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 通过拉回理想层，对平坦且有限表示的闭族作基变换。 -/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry

universe u

variable {S T : Scheme.{u}} (P : Over S) (I : P.left.IdealSheafData) (f : T ⟶ S)

/-- 从拉回所得的闭子概形到原闭子概形的态射。 -/
def ClosedFamily.BaseChange.closedFamilyBaseChangeMap :
    (I.comap (pullback.fst P.hom f)).subscheme ⟶ I.subscheme :=
  (I.comapIso (pullback.fst P.hom f)).hom ≫ pullback.snd (pullback.fst P.hom f) I.subschemeι

/-- 拉回理想层给出族概形之间实际的基变换方块。 -/
theorem ClosedFamily.BaseChange.closedFamilyBaseChange_isPullback :
    IsPullback (ClosedFamily.BaseChange.closedFamilyBaseChangeMap P I f)
      ((I.comap (pullback.fst P.hom f)).subschemeι ≫ pullback.snd P.hom f)
      (I.subschemeι ≫ P.hom) f := by
  let p := pullback.fst P.hom f
  have hs : IsPullback (I.comap p).subschemeι (ClosedFamily.BaseChange.closedFamilyBaseChangeMap P I f) p I.subschemeι := by
    apply isPullback_of_isClosedImmersion
    · calc
        (I.comap p).subschemeι ≫ p = ((I.comapIso p).hom ≫ pullback.fst p I.subschemeι) ≫ p :=
          congrArg (fun a => a ≫ p) (I.comapIso_hom_fst p).symm
        _ = ClosedFamily.BaseChange.closedFamilyBaseChangeMap P I f ≫ I.subschemeι := by
          rw [Category.assoc, pullback.condition, ← Category.assoc]
          rfl
    · rw [I.ker_subschemeι, (I.comap p).ker_subschemeι]
  exact hs.flip.paste_vert (IsPullback.of_hasPullback P.hom f)

variable {P}

/-- 基变换保持闭族的平坦性和局部有限表示性。 -/
def Closed.Families.FlatClosedFamily.baseChange (F : Closed.Families.FlatClosedFamily P) (f : T ⟶ S) :
    Closed.Families.FlatClosedFamily ((Over.pullback f).obj P) where
  ideal := F.ideal.comap (pullback.fst P.hom f)
  flat := MorphismProperty.of_isPullback (P := @Flat)
    (ClosedFamily.BaseChange.closedFamilyBaseChange_isPullback P F.ideal f) F.flat
  locallyFinitePresentation := MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation)
    (ClosedFamily.BaseChange.closedFamilyBaseChange_isPullback P F.ideal f) F.locallyFinitePresentation

/-- 拉回理想所对应的族概形在新基底上与原族的
通常拉回典范同构。 -/
def Closed.Families.FlatClosedFamily.baseChangeIso (F : Closed.Families.FlatClosedFamily P) (f : T ⟶ S) :
    (F.baseChange f).scheme ≅ (Over.pullback f).obj F.scheme :=
  Over.isoMk (ClosedFamily.BaseChange.closedFamilyBaseChange_isPullback P F.ideal f).isoPullback
    (ClosedFamily.BaseChange.closedFamilyBaseChange_isPullback P F.ideal f).isoPullback_hom_snd

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
