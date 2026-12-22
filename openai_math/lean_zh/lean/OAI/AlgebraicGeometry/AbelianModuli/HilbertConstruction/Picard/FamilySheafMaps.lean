import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Picard.FamilyMaps
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 族诱导的层映射 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Picard.FamilySheafMaps

noncomputable section

/-! 族的态射对相对 Picard 层的作用与实际的线丛类相容。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {S : Scheme.{u}} {X Y : Over S}

/-- 沿族的概形之间的态射拉回相对 Picard 层。 -/
def relativePicardSheafMap (f : X ⟶ Y) : PicardSheaf.relativePicardSheaf Y ⟶ PicardSheaf.relativePicardSheaf X :=
  (presheafToSheaf (Scheme.fppfTopology.over S) (Type (u + 1))).map (FamilyMaps.relativePicardPresheafMap f)

/-- 实际线丛类的拉回与 Picard 层之间的诱导映射一致。 -/
theorem relativePicardSheafMap_toRelative (f : X ⟶ Y) (T : Over S)
    (q : (PicardSheaf.relativePicardPresheaf Y).obj (.op T)) :
    (relativePicardSheafMap f).hom.app (.op T) ((PicardSheaf.toRelativePicard Y).app (.op T) q) =
      (PicardSheaf.toRelativePicard X).app (.op T) ((FamilyMaps.relativePicardPresheafMap f).app (.op T) q) :=
  (ConcreteCategory.congr_hom
    (NatTrans.congr_app (toSheafify_naturality (Scheme.fppfTopology.over S)
      (FamilyMaps.relativePicardPresheafMap f)) (.op T)) q).symm

/-- 族所诱导的映射保持平凡 Picard 类。 -/
theorem relativePicardSheafMap_trivial (f : X ⟶ Y) (T : Over S) :
    (relativePicardSheafMap f).hom.app (.op T) (PicardSheaf.trivialPicardClass Y T) = PicardSheaf.trivialPicardClass X T :=
  (relativePicardSheafMap_toRelative f T
    (Line.Bundles.LineBundle.trivialClass ((PicardSheaf.familySchemeFunctor Y).obj T))).trans
      (congrArg (fun q => (PicardSheaf.toRelativePicard X).app (.op T) q)
        (Line.Bundles.LineBundle.pullbackClass_trivial ((FamilyMaps.familySchemeMap f).app T)))

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Picard.FamilySheafMaps
