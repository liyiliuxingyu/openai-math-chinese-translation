import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.TranslationFamilyMaps
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 族之间的映射 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 齐性 Picard 类及齐性 Picard 层关于阿贝尔概形同态是反变的。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {S : Scheme.{u}} {g h : ℕ} {A : Abelian.Schemes.AbelianScheme g S} {B : Abelian.Schemes.AbelianScheme h S}

/-- 沿群概形态射作拉回保持线丛类的齐性。 -/
theorem Abelian.Schemes.AbelianScheme.IsHomogeneousPicardClass.familyMap
    (f : A.scheme ⟶ B.scheme) [IsMonHom f] {T : Over S}
    {q : (Picard.PicardSheaf.relativePicardPresheaf B.scheme).obj (.op T)} (hq : B.IsHomogeneousPicardClass T q) :
    A.IsHomogeneousPicardClass T ((Picard.FamilyMaps.relativePicardPresheafMap f).app (.op T) q) := by
  intro U k a
  have ht := Abelian.Schemes.AbelianScheme.TranslationInvariant.familyMap f a
    ((Picard.PicardSheaf.relativePicardPresheaf B.scheme).map k.op q) (hq U k (a ≫ f))
  have hn := (Picard.FamilyMaps.relativePicardPresheafMap f).naturality_apply k.op q
  exact (congrArg (fun q' => A.TranslationInvariant a q') hn).mp ht

/-- 齐性线丛类预层上的拉回。 -/
def Homogeneous.FamilyMaps.homogeneousPicardPresheafMap (f : A.scheme ⟶ B.scheme) [IsMonHom f] :
    B.homogeneousPicardPresheaf ⟶ A.homogeneousPicardPresheaf where
  app T := TypeCat.ofHom (fun q => ⟨(Picard.FamilyMaps.relativePicardPresheafMap f).app T q.val, q.property.familyMap f⟩)
  naturality T U k := by
    apply ConcreteCategory.ext_apply
    intro q
    apply Subtype.ext
    exact (Picard.FamilyMaps.relativePicardPresheafMap f).naturality_apply k q.val

/-- 阿贝尔概形之间的同构给出齐性 Picard 预层之间的同构。 -/
def Homogeneous.FamilyMaps.homogeneousPicardPresheafFamilyIso (e : A.scheme ≅ B.scheme) [IsMonHom e.hom] :
    B.homogeneousPicardPresheaf ≅ A.homogeneousPicardPresheaf where
  hom := Homogeneous.FamilyMaps.homogeneousPicardPresheafMap e.hom
  inv := Homogeneous.FamilyMaps.homogeneousPicardPresheafMap e.inv
  hom_inv_id := by
    apply NatTrans.ext
    funext T
    apply ConcreteCategory.ext_apply
    intro q
    apply Subtype.ext
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (Picard.FamilyMaps.relativePicardPresheafIso e).hom_inv_id T) q.val
  inv_hom_id := by
    apply NatTrans.ext
    funext T
    apply ConcreteCategory.ext_apply
    intro q
    apply Subtype.ext
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (Picard.FamilyMaps.relativePicardPresheafIso e).inv_hom_id T) q.val

/-- 齐性 Picard 层在阿贝尔概形同构下不变。 -/
def Homogeneous.FamilyMaps.homogeneousPicardFamilyIso (e : A.scheme ≅ B.scheme) [IsMonHom e.hom] :
    B.homogeneousPicardSheaf ≅ A.homogeneousPicardSheaf :=
  (presheafToSheaf (Scheme.fppfTopology.over S) (Type (u + 1))).mapIso
    (Homogeneous.FamilyMaps.homogeneousPicardPresheafFamilyIso e)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
