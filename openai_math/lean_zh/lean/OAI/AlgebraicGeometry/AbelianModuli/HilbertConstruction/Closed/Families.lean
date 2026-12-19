import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.ProjectivePresentations
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 族 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Closed.Families

noncomputable section

/-!
固定环境概形中的平坦有限表现闭族，用其实际的理想层
记录。这些是后续构造嵌入族所用的参数对象，
这里不假定存在表示概形。
-/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry

universe u

variable {S T : Scheme.{u}}

/-- 环境 `S`-概形的一个闭子概形，在 `S` 上平坦且局部有限表现。 -/
structure FlatClosedFamily (P : Over S) where
  ideal : P.left.IdealSheafData
  flat : Flat (ideal.subschemeι ≫ P.hom)
  locallyFinitePresentation : LocallyOfFinitePresentation (ideal.subschemeι ≫ P.hom)

attribute [instance] FlatClosedFamily.flat FlatClosedFamily.locallyFinitePresentation

namespace FlatClosedFamily

variable {P : Over S}

/-- 由该理想截出的族概形。 -/
def scheme (F : FlatClosedFamily P) : Over S := Over.mk (F.ideal.subschemeι ≫ P.hom)

/-- 该族概形到环境概形的闭包含。 -/
def inclusion (F : FlatClosedFamily P) : F.scheme ⟶ P := Over.homMk F.ideal.subschemeι rfl

instance inclusion_closedImmersion (F : FlatClosedFamily P) : IsClosedImmersion F.inclusion.left :=
  inferInstanceAs (IsClosedImmersion F.ideal.subschemeι)

theorem proper (F : FlatClosedFamily P) [IsProper P.hom] : IsProper F.scheme.hom :=
  inferInstanceAs (IsProper (F.ideal.subschemeι ≫ P.hom))

/-- 一个带嵌入的平坦有限表现概形确定其理想层族。 -/
def ofEmbedding {Z : Over S} (i : Z ⟶ P) [IsClosedImmersion i.left]
    [Flat Z.hom] [LocallyOfFinitePresentation Z.hom] : FlatClosedFamily P := by
  let e := asIso i.left.toImage
  have he : e.hom ≫ (i.left.ker.subschemeι ≫ P.hom) = Z.hom :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (fun a => a ≫ P.hom) i.left.toImage_imageι).trans i.w)
  have hq : i.left.ker.subschemeι ≫ P.hom = e.inv ≫ Z.hom := by
    rw [← he]
    simp only [Iso.inv_hom_id_assoc]
  exact ⟨i.left.ker, hq.symm ▸ (inferInstance : Flat (e.inv ≫ Z.hom)),
    hq.symm ▸ (inferInstance : LocallyOfFinitePresentation (e.inv ≫ Z.hom))⟩

/-- 由理想层族可在基底上还原原来的带嵌入概形。 -/
def ofEmbeddingIso {Z : Over S} (i : Z ⟶ P) [IsClosedImmersion i.left]
    [Flat Z.hom] [LocallyOfFinitePresentation Z.hom] :
    Z ≅ (ofEmbedding i).scheme := by
  let e : Z.left ≅ i.left.ker.subscheme := asIso i.left.toImage
  exact Over.isoMk e
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (fun a => a ≫ P.hom) i.left.toImage_imageι).trans i.w))

end FlatClosedFamily

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Closed.Families
