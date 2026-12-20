import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.IdealGluing
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Directed.OpenRefinement
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 开覆盖上理想的匹配 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.IdealOpenMatching

noncomputable section

/-! 任意小开覆盖上拟凝聚理想的有效粘合。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {X : Scheme.{u}} (C : Scheme.OpenCover.{u} X)

/-- 开覆盖上限制到每个公共检验概形后都相等的理想。 -/
structure IdealOpenMatchingData where
  ideal : ∀ i, (C.X i).IdealSheafData
  compatible : ∀ {W : Scheme.{u}} (i j : C.I₀) (a : W ⟶ C.X i) (b : W ⟶ C.X j),
    a ≫ C.f i = b ≫ C.f j → (ideal i).comap a = (ideal j).comap b

namespace IdealOpenMatchingData

variable {C} (D : IdealOpenMatchingData C)

/-- 把匹配的理想限制到局部有向的仿射加细上。 -/
def refinement : IdealDescent.IdealDescentData (Directed.OpenRefinement.directedOpenRefinement C) where
  ideal i := (D.ideal i.1).comap (Directed.OpenRefinement.directedOpenRefinement_toMember C i)
  compatible {i j} f := by
    let a := (Directed.OpenRefinement.directedOpenRefinement C).trans f
    let qᵢ := Directed.OpenRefinement.directedOpenRefinement_toMember C i
    let qⱼ := Directed.OpenRefinement.directedOpenRefinement_toMember C j
    have hw : (a ≫ qⱼ) ≫ C.f j.1 = qᵢ ≫ C.f i.1 := by
      rw [Category.assoc, Directed.OpenRefinement.directedOpenRefinement_toMember_map,
        Scheme.Cover.trans_map, Directed.OpenRefinement.directedOpenRefinement_toMember_map]
    exact ((D.ideal j.1).comap_comp a qⱼ).symm.trans
      (D.compatible j.1 i.1 (a ≫ qⱼ) qᵢ hw)

/-- 在仿射加细上粘合而得的整体理想。 -/
def glue : X.IdealSheafData := D.refinement.gluedIdeal

/-- 粘合后的理想在原覆盖的每个成员上都还原为原理想。 -/
theorem glue_comap (i : C.I₀) : D.glue.comap (C.f i) = D.ideal i := by
  apply ClosedFamily.OpenEquality.ideal_eq_of_open_cover (C.X i).directedAffineCover
  intro v
  exact (D.glue.comap_comp ((C.X i).directedAffineCover.f v) (C.f i)).symm.trans
    (D.refinement.gluedIdeal_comap ⟨i, v⟩)

/-- 任意小开覆盖上的匹配理想都可唯一地粘合成整体理想。 -/
theorem existsUnique_glue : ∃! I : X.IdealSheafData, ∀ i, I.comap (C.f i) = D.ideal i := by
  refine ⟨D.glue, D.glue_comap, ?_⟩
  intro I hI
  exact ClosedFamily.OpenEquality.ideal_eq_of_open_cover C I D.glue (fun i => (hI i).trans (D.glue_comap i).symm)

end IdealOpenMatchingData

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.IdealOpenMatching
