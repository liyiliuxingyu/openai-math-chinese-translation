import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Homogeneous.FamilyMaps
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 族所诱导的层映射 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Homogeneous.FamilySheafMaps

noncomputable section

/-! 齐性 Picard 层之间的映射保持实际的线丛类和原点。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {S : Scheme.{u}} {g h : ℕ} {A : Abelian.Schemes.AbelianScheme g S} {B : Abelian.Schemes.AbelianScheme h S}

/-- 沿群概形态射作齐性 Picard 层的拉回。 -/
def homogeneousPicardSheafFamilyMap (f : A.scheme ⟶ B.scheme) [IsMonHom f] :
    B.homogeneousPicardSheaf ⟶ A.homogeneousPicardSheaf :=
  (presheafToSheaf (Scheme.fppfTopology.over S) (Type (u + 1))).map (FamilyMaps.homogeneousPicardPresheafMap f)

/-- 齐性 Picard 层上沿族映射的拉回与实际线丛的拉回一致。 -/
theorem homogeneousPicardSheafFamilyMap_toSheafify (f : A.scheme ⟶ B.scheme) [IsMonHom f]
    (T : Over S) (q : B.homogeneousPicardPresheaf.obj (.op T)) :
    (homogeneousPicardSheafFamilyMap f).hom.app (.op T)
      ((toSheafify (Scheme.fppfTopology.over S) B.homogeneousPicardPresheaf).app (.op T) q) =
    (toSheafify (Scheme.fppfTopology.over S) A.homogeneousPicardPresheaf).app (.op T)
      ((FamilyMaps.homogeneousPicardPresheafMap f).app (.op T) q) :=
  (ConcreteCategory.congr_hom
    (NatTrans.congr_app (toSheafify_naturality (Scheme.fppfTopology.over S)
      (FamilyMaps.homogeneousPicardPresheafMap f)) (.op T)) q).symm

/-- 沿族映射的拉回固定平凡的齐性 Picard 类。 -/
theorem homogeneousPicardSheafFamilyMap_trivial (f : A.scheme ⟶ B.scheme) [IsMonHom f]
    (T : Over S) :
    (homogeneousPicardSheafFamilyMap f).hom.app (.op T) (B.trivialHomogeneousPicardClass T) =
      A.trivialHomogeneousPicardClass T := by
  let q : B.homogeneousPicardPresheaf.obj (.op T) :=
    ⟨Line.Bundles.LineBundle.trivialClass ((Picard.PicardSheaf.familySchemeFunctor B.scheme).obj T), B.trivialClass_homogeneous T⟩
  have hq : (FamilyMaps.homogeneousPicardPresheafMap f).app (.op T) q =
      (⟨Line.Bundles.LineBundle.trivialClass ((Picard.PicardSheaf.familySchemeFunctor A.scheme).obj T), A.trivialClass_homogeneous T⟩ :
        A.homogeneousPicardPresheaf.obj (.op T)) := by
    apply Subtype.ext
    exact Line.Bundles.LineBundle.pullbackClass_trivial ((Picard.FamilyMaps.familySchemeMap f).app T)
  exact (homogeneousPicardSheafFamilyMap_toSheafify f T q).trans
    (congrArg (fun q' =>
      (toSheafify (Scheme.fppfTopology.over S) A.homogeneousPicardPresheaf).app (.op T) q') hq)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Homogeneous.FamilySheafMaps
