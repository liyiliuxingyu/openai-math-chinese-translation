import Mathlib.AlgebraicGeometry.Cover.Directed
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 开覆盖的加细 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Directed.OpenRefinement

noncomputable section

/-! 每个开覆盖都有一个由仿射开子概形组成的局部有向加细。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {X : Scheme.{u}}

/-- 用每个覆盖成员的全部仿射开子概形加细该成员。 -/
def directedOpenRefinement (C : X.OpenCover) : X.OpenCover :=
  C.bind (fun i => (C.X i).directedAffineCover)

/-- 按加细覆盖的各成员在原概形中的像的包含关系排序。 -/
instance directedOpenRefinement_preorder (C : X.OpenCover) :
    Preorder (directedOpenRefinement C).I₀ :=
  Preorder.lift (fun i => ((directedOpenRefinement C).f i).opensRange)

/-- 加细后所得各仿射开集的像构成环境空间的拓扑基。 -/
theorem directedOpenRefinement_isBasis (C : X.OpenCover) :
    TopologicalSpace.Opens.IsBasis
      (Set.range (fun i => ((directedOpenRefinement C).f i).opensRange)) := by
  apply TopologicalSpace.Opens.isBasis_iff_nbhd.mpr
  intro U x hx
  obtain ⟨i, y, rfl⟩ := C.exists_eq x
  obtain ⟨V, hV, hy, hVU⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp
    (C.X i).isBasis_affineOpens (show y ∈ (C.f i) ⁻¹ᵁ U from hx)
  let k : (directedOpenRefinement C).I₀ := ⟨i, ⟨V, hV⟩⟩
  refine ⟨((directedOpenRefinement C).f k).opensRange, ⟨k, rfl⟩, ?_, ?_⟩
  · exact ⟨⟨y, hy⟩, rfl⟩
  · rintro z ⟨w, rfl⟩
    exact hVU w.property

/-- 因此，每个普通开覆盖都有一个局部有向的仿射加细。 -/
instance directedOpenRefinement_locallyDirected (C : X.OpenCover) :
    (directedOpenRefinement C).LocallyDirected :=
  Scheme.Cover.LocallyDirected.ofIsBasisOpensRange Iff.rfl (directedOpenRefinement_isBasis C)

/-- 每个加细后的成员都有原来的包含映射，映入给定覆盖的某个成员。 -/
def directedOpenRefinement_toMember (C : X.OpenCover) (i : (directedOpenRefinement C).I₀) :
    (directedOpenRefinement C).X i ⟶ C.X i.1 :=
  (C.X i.1).directedAffineCover.f i.2

theorem directedOpenRefinement_toMember_map (C : X.OpenCover) (i : (directedOpenRefinement C).I₀) :
    directedOpenRefinement_toMember C i ≫ C.f i.1 = (directedOpenRefinement C).f i := rfl

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Directed.OpenRefinement
