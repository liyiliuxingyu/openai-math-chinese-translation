import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Embedded.FamilyDescentData
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 族的粘合 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Embedded.FamilyGluing.EmbeddedFamilyDescentData

noncomputable section

/-! 嵌入平坦族沿底概形的局部有向开覆盖的有效下降。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {S : Scheme.{u}} {P T : Over S} {C : T.left.OpenCover}
variable [Category C.I₀] [C.LocallyDirected] [Small.{u} C.I₀] [Quiver.IsThin C.I₀]
variable (D : FamilyDescentData.EmbeddedFamilyDescentData P T C)

local instance : Small.{u} (C.pullback₁ (FamilyFunctor.embeddedFamilyAmbient P T).hom).I₀ :=
  inferInstanceAs (Small.{u} C.I₀)

local instance : Quiver.IsThin (C.pullback₁ (FamilyFunctor.embeddedFamilyAmbient P T).hom).I₀ :=
  inferInstanceAs (Quiver.IsThin C.I₀)

/-- 由相容局部族得到的整体嵌入平坦族。 -/
def _root_.OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Embedded.FamilyDescentData.EmbeddedFamilyDescentData.glue : Closed.Families.FlatClosedFamily (FamilyFunctor.embeddedFamilyAmbient P T) :=
  Closed.Families.FlatClosedFamily.glue D.idealDescentData D.canonicalFamily_flat D.canonicalFamily_locallyFinitePresentation

/-- 粘合所得理想在底概形覆盖的每个成员上的拉回恰为原理想。 -/
theorem _root_.OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Embedded.FamilyDescentData.EmbeddedFamilyDescentData.glue_ideal_pullback (i : C.I₀) :
    D.glue.ideal.comap (FamilyFunctor.embeddedFamilyAmbientMap P (FamilyOpenCover.overOpenCoverMap T C i)) = (D.family i).ideal := by
  let e := CoverComparisons.embeddedCoverIso P T C i
  let b := (C.pullback₁ (FamilyFunctor.embeddedFamilyAmbient P T).hom).f i
  let c := FamilyFunctor.embeddedFamilyAmbientMap P (FamilyOpenCover.overOpenCoverMap T C i)
  have hi : D.glue.ideal.comap b = (D.family i).ideal.comap e.inv.left :=
    Closed.Families.FlatClosedFamily.glue_ideal_comap D.idealDescentData D.canonicalFamily_flat
      D.canonicalFamily_locallyFinitePresentation i
  have he : e.hom.left ≫ b = c :=
    (FamilyFunctor.embeddedFamilyAmbient_isPullback P (FamilyOpenCover.overOpenCoverMap T C i)).isoPullback_hom_fst
  have hee : e.hom.left ≫ e.inv.left =
      𝟙 (FamilyFunctor.embeddedFamilyAmbient P (FamilyOpenCover.overOpenCoverObject T C i)).left :=
    congrArg Over.Hom.left e.hom_inv_id
  change D.glue.ideal.comap c = (D.family i).ideal
  exact (congrArg (fun a => D.glue.ideal.comap a) he.symm).trans
    ((D.glue.ideal.comap_comp e.hom.left b).trans
      ((congrArg (fun I => I.comap e.hom.left) hi).trans
        (((D.family i).ideal.comap_comp e.hom.left e.inv.left).symm.trans
          ((congrArg (fun a => (D.family i).ideal.comap a) hee).trans
            (D.family i).ideal.comap_id))))

/-- 整体族的各个限制就是给定的局部平坦族。 -/
theorem _root_.OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Embedded.FamilyDescentData.EmbeddedFamilyDescentData.glue_pullback (i : C.I₀) :
    (FamilyFunctor.embeddedFlatFamilyFunctor P).map (FamilyOpenCover.overOpenCoverMap T C i).op D.glue = D.family i :=
  Closed.Families.FlatClosedFamily.ext (D.glue_ideal_pullback i)

/-- 底概形的有向覆盖上的相容嵌入平坦族可唯一粘合。 -/
theorem _root_.OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Embedded.FamilyDescentData.EmbeddedFamilyDescentData.existsUnique_glue : ∃! F : Closed.Families.FlatClosedFamily (FamilyFunctor.embeddedFamilyAmbient P T),
    ∀ i, (FamilyFunctor.embeddedFlatFamilyFunctor P).map (FamilyOpenCover.overOpenCoverMap T C i).op F = D.family i := by
  refine ⟨D.glue, D.glue_pullback, ?_⟩
  intro F hF
  exact FamilyOpenCover.embeddedFlatFamily_eq_of_open_cover C F D.glue
    (fun i => (hF i).trans (D.glue_pullback i).symm)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Embedded.FamilyGluing.EmbeddedFamilyDescentData
