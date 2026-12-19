import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Embedded.FamilyMatching
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Embedded.FamilyCoverEquality
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 沿开覆盖粘合族 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Embedded

noncomputable section

/-! 底概形的任意小开覆盖上相互匹配的嵌入平坦族都可唯一粘合。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {S : Scheme.{u}} {P T : Over S} {C : Scheme.OpenCover.{u} T.left}
variable (D : FamilyMatching.EmbeddedFamilyMatchingData P T C)

/-- 通过粘合局部有向的仿射加细上的族来粘合原匹配族。 -/
def FamilyMatching.EmbeddedFamilyMatchingData.glue : Closed.Families.FlatClosedFamily (FamilyFunctor.embeddedFamilyAmbient P T) := D.refinement.glue

theorem FamilyMatching.EmbeddedFamilyMatchingData.glue_refinement_pullback (k : (Directed.OpenRefinement.directedOpenRefinement C).I₀) :
    (FamilyFunctor.embeddedFlatFamilyFunctor P).map (FamilyOpenCover.overOpenCoverMap T (Directed.OpenRefinement.directedOpenRefinement C) k).op D.glue =
      (FamilyFunctor.embeddedFlatFamilyFunctor P).map (FamilyMatching.directedRefinementOverMap T C k).op (D.family k.1) :=
  D.refinement.glue_pullback k

/-- 与仿射加细匹配的族也与原覆盖匹配。 -/
theorem FamilyMatching.EmbeddedFamilyMatchingData.restrict_of_refinement (F : Closed.Families.FlatClosedFamily (FamilyFunctor.embeddedFamilyAmbient P T))
    (hF : ∀ k : (Directed.OpenRefinement.directedOpenRefinement C).I₀,
      (FamilyFunctor.embeddedFlatFamilyFunctor P).map (FamilyOpenCover.overOpenCoverMap T (Directed.OpenRefinement.directedOpenRefinement C) k).op F =
        (FamilyFunctor.embeddedFlatFamilyFunctor P).map (FamilyMatching.directedRefinementOverMap T C k).op (D.family k.1))
    (i : C.I₀) :
    (FamilyFunctor.embeddedFlatFamilyFunctor P).map (FamilyOpenCover.overOpenCoverMap T C i).op F = D.family i := by
  let V (v : (C.X i).affineOpens) : Over S :=
    FamilyOpenCover.overOpenCoverObject T (Directed.OpenRefinement.directedOpenRefinement C) ⟨i, v⟩
  let f (v : (C.X i).affineOpens) : V v ⟶ FamilyOpenCover.overOpenCoverObject T C i :=
    FamilyMatching.directedRefinementOverMap T C ⟨i, v⟩
  have (v : (C.X i).affineOpens) : IsOpenImmersion (f v).left :=
    inferInstanceAs (IsOpenImmersion v.1.ι)
  have hc : ∀ x : (FamilyOpenCover.overOpenCoverObject T C i).left, ∃ v y, (f v).left y = x := by
    intro x
    obtain ⟨v, y, hy⟩ := (C.X i).directedAffineCover.exists_eq x
    exact ⟨v, y, hy⟩
  apply FamilyCoverEquality.embeddedFlatFamily_eq_of_covering_maps V f hc
    ((FamilyFunctor.embeddedFlatFamilyFunctor P).map (FamilyOpenCover.overOpenCoverMap T C i).op F) (D.family i)
  intro v
  have he : F.ideal.comap
      (FamilyFunctor.embeddedFamilyAmbientMap P (FamilyOpenCover.overOpenCoverMap T (Directed.OpenRefinement.directedOpenRefinement C) ⟨i, v⟩)) =
      (D.family i).ideal.comap (FamilyFunctor.embeddedFamilyAmbientMap P (f v)) :=
    congrArg Closed.Families.FlatClosedFamily.ideal (hF ⟨i, v⟩)
  apply Closed.Families.FlatClosedFamily.ext
  change (F.ideal.comap (FamilyFunctor.embeddedFamilyAmbientMap P (FamilyOpenCover.overOpenCoverMap T C i))).comap
    (FamilyFunctor.embeddedFamilyAmbientMap P (f v)) = (D.family i).ideal.comap (FamilyFunctor.embeddedFamilyAmbientMap P (f v))
  rw [← Scheme.IdealSheafData.comap_comp, ← PullbackIdentity.embeddedFamilyAmbientMap_comp]
  have hf : f v ≫ FamilyOpenCover.overOpenCoverMap T C i =
      FamilyOpenCover.overOpenCoverMap T (Directed.OpenRefinement.directedOpenRefinement C) ⟨i, v⟩ := FamilyMatching.directedRefinementOverMap_base T C ⟨i, v⟩
  exact (congrArg (fun a => F.ideal.comap (FamilyFunctor.embeddedFamilyAmbientMap P a)) hf).trans he

/-- 整体族的限制恢复原开覆盖每个成员上的族。 -/
theorem FamilyMatching.EmbeddedFamilyMatchingData.glue_pullback (i : C.I₀) :
    (FamilyFunctor.embeddedFlatFamilyFunctor P).map (FamilyOpenCover.overOpenCoverMap T C i).op D.glue = D.family i :=
  D.restrict_of_refinement D.glue D.glue_refinement_pullback i

/-- 小开覆盖上的任意匹配族都可粘合为唯一的嵌入平坦族。 -/
theorem FamilyMatching.EmbeddedFamilyMatchingData.existsUnique_glue : ∃! F : Closed.Families.FlatClosedFamily (FamilyFunctor.embeddedFamilyAmbient P T),
    ∀ i, (FamilyFunctor.embeddedFlatFamilyFunctor P).map (FamilyOpenCover.overOpenCoverMap T C i).op F = D.family i := by
  refine ⟨D.glue, D.glue_pullback, ?_⟩
  intro F hF
  exact FamilyOpenCover.embeddedFlatFamily_eq_of_open_cover C F D.glue
    (fun i => (hF i).trans (D.glue_pullback i).symm)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Embedded
