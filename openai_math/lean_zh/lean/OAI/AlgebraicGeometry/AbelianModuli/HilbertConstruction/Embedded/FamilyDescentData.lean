import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Embedded.CoverComparisons
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ClosedFamily.AmbientTransport
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ClosedFamily.Gluing
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 族的下降数据 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Embedded.FamilyDescentData

noncomputable section

/-! 底概形的有向覆盖上的相容嵌入平坦族给出有效的理想下降数据。 -/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry

universe u

variable {S : Scheme.{u}} (P T : Over S) (C : T.left.OpenCover)
variable [Category C.I₀] [C.LocallyDirected]

/-- 在底概形的有向覆盖的全部过渡映射下相符的局部嵌入族。 -/
structure EmbeddedFamilyDescentData where
  family : ∀ i, Closed.Families.FlatClosedFamily (FamilyFunctor.embeddedFamilyAmbient P (FamilyOpenCover.overOpenCoverObject T C i))
  compatible : ∀ {i j} (f : i ⟶ j),
    (FamilyFunctor.embeddedFlatFamilyFunctor P).map (CoverComparisons.overOpenCoverTransition T C f).op (family j) = family i

namespace EmbeddedFamilyDescentData

variable {P T C} (D : EmbeddedFamilyDescentData P T C)

/-- 将各局部理想族搬运到通常的拉回环境概形上。 -/
def canonicalFamily (i : C.I₀) : Closed.Families.FlatClosedFamily (CoverComparisons.coverPullbackAmbient P T C i) :=
  (D.family i).changeAmbient (CoverComparisons.embeddedCoverIso P T C i)

/-- 搬运后的理想在拉回覆盖的具体过渡映射下相符。 -/
def idealDescentData : IdealDescent.IdealDescentData (C.pullback₁ (FamilyFunctor.embeddedFamilyAmbient P T).hom) where
  ideal i := (D.canonicalFamily i).ideal
  compatible {i j} f := by
    let eᵢ := (CoverComparisons.embeddedCoverIso P T C i).inv.left
    let eⱼ := (CoverComparisons.embeddedCoverIso P T C j).inv.left
    let a := FamilyFunctor.embeddedFamilyAmbientMap P (CoverComparisons.overOpenCoverTransition T C f)
    let d := Scheme.Cover.trans (C.pullback₁ (FamilyFunctor.embeddedFamilyAmbient P T).hom) f
    have he : eᵢ ≫ a = d ≫ eⱼ := CoverComparisons.embeddedCoverIso_inv_transition P T C f
    have hc : (D.family j).ideal.comap a = (D.family i).ideal :=
      congrArg Closed.Families.FlatClosedFamily.ideal (D.compatible f)
    change ((D.family j).ideal.comap eⱼ).comap d = (D.family i).ideal.comap eᵢ
    exact ((D.family j).ideal.comap_comp d eⱼ).symm.trans
      ((congrArg (fun p => (D.family j).ideal.comap p) he.symm).trans
        (((D.family j).ideal.comap_comp eᵢ a).trans
          (congrArg (fun I => I.comap eᵢ) hc)))

/-- 局部对象到整个底概形的结构映射是先取它到覆盖成员的结构映射，
再与该成员到底概形的开浸入复合所得的映射。 -/
theorem canonicalFamily_structure (i : C.I₀) :
    (D.idealDescentData.ideal i).subschemeι ≫
      (C.pullback₁ (FamilyFunctor.embeddedFamilyAmbient P T).hom).f i ≫ (FamilyFunctor.embeddedFamilyAmbient P T).hom =
      (D.canonicalFamily i).scheme.hom ≫ C.f i := by
  change (D.canonicalFamily i).ideal.subschemeι ≫
    pullback.fst (FamilyFunctor.embeddedFamilyAmbient P T).hom (C.f i) ≫ (FamilyFunctor.embeddedFamilyAmbient P T).hom =
    ((D.canonicalFamily i).ideal.subschemeι ≫ pullback.snd (FamilyFunctor.embeddedFamilyAmbient P T).hom (C.f i)) ≫ C.f i
  exact (congrArg (fun p => (D.canonicalFamily i).ideal.subschemeι ≫ p)
    (pullback.condition (f := (FamilyFunctor.embeddedFamilyAmbient P T).hom) (g := C.f i))).trans
      (Category.assoc _ _ _).symm

theorem canonicalFamily_flat (i : C.I₀) :
    Flat ((D.idealDescentData.ideal i).subschemeι ≫
      (C.pullback₁ (FamilyFunctor.embeddedFamilyAmbient P T).hom).f i ≫ (FamilyFunctor.embeddedFamilyAmbient P T).hom) := by
  have : Flat (D.canonicalFamily i).scheme.hom := (D.canonicalFamily i).flat
  exact (D.canonicalFamily_structure i).symm ▸
    (inferInstance : Flat ((D.canonicalFamily i).scheme.hom ≫ C.f i))

theorem canonicalFamily_locallyFinitePresentation (i : C.I₀) :
    LocallyOfFinitePresentation ((D.idealDescentData.ideal i).subschemeι ≫
      (C.pullback₁ (FamilyFunctor.embeddedFamilyAmbient P T).hom).f i ≫ (FamilyFunctor.embeddedFamilyAmbient P T).hom) := by
  have : LocallyOfFinitePresentation (D.canonicalFamily i).scheme.hom :=
    (D.canonicalFamily i).locallyFinitePresentation
  exact (D.canonicalFamily_structure i).symm ▸
    (inferInstance : LocallyOfFinitePresentation ((D.canonicalFamily i).scheme.hom ≫ C.f i))

end EmbeddedFamilyDescentData

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Embedded.FamilyDescentData
