import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Embedded.FamilyOpenCover
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 借助覆盖判定族相等 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Embedded.FamilyCoverEquality

noncomputable section

/-! 利用由任意测试概形映射给出的开覆盖判定嵌入族相等。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u v

variable {S : Scheme.{u}} {P T : Over S} {ι : Type v}

/-- 任何联合覆盖的测试概形开浸入族都给出测试环境概形的一个覆盖。 -/
def embeddedAmbientCoverOfMaps (V : ι → Over S) (f : ∀ i, V i ⟶ T)
    [∀ i, IsOpenImmersion (f i).left]
    (hc : ∀ x : T.left, ∃ i y, (f i).left y = x) :
    Scheme.OpenCover.{v} (FamilyFunctor.embeddedFamilyAmbient P T).left := by
  let C : T.left.OpenCover := Scheme.Cover.mkOfCovers ι (fun i => (V i).left)
    (fun i => (f i).left) hc
  exact Scheme.Cover.copy (C.pullback₁ (FamilyFunctor.embeddedFamilyAmbient P T).hom) ι
    (fun i => (FamilyFunctor.embeddedFamilyAmbient P (V i)).left)
    (fun i => FamilyFunctor.embeddedFamilyAmbientMap P (f i)) (Equiv.refl _)
    (fun i => (FamilyFunctor.embeddedFamilyAmbient_isPullback P (f i)).isoPullback)
    (fun i => (FamilyFunctor.embeddedFamilyAmbient_isPullback P (f i)).isoPullback_hom_fst.symm)

/-- 若在测试概形映射构成的任一开覆盖族上相同，则整体相同。 -/
theorem embeddedFlatFamily_eq_of_covering_maps (V : ι → Over S) (f : ∀ i, V i ⟶ T)
    [∀ i, IsOpenImmersion (f i).left]
    (hc : ∀ x : T.left, ∃ i y, (f i).left y = x)
    (F G : Closed.Families.FlatClosedFamily (FamilyFunctor.embeddedFamilyAmbient P T))
    (h : ∀ i, (FamilyFunctor.embeddedFlatFamilyFunctor P).map (f i).op F =
      (FamilyFunctor.embeddedFlatFamilyFunctor P).map (f i).op G) : F = G := by
  apply F.ext_on_open_cover G (embeddedAmbientCoverOfMaps V f hc)
  intro i
  exact congrArg Closed.Families.FlatClosedFamily.ideal (h i)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Embedded.FamilyCoverEquality
