import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Directed.OpenRefinement
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Embedded.FamilyGluing
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 嵌入族的匹配 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Embedded.FamilyMatching

noncomputable section

/-! 底概形的任意开覆盖上的匹配嵌入族限制后给出相容的有向下降数据。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {S : Scheme.{u}} (P T : Over S) (C : T.left.OpenCover)

/-- 从加细后的测试概形到包含它的原覆盖成员的映射。 -/
def directedRefinementOverMap (k : (Directed.OpenRefinement.directedOpenRefinement C).I₀) :
    FamilyOpenCover.overOpenCoverObject T (Directed.OpenRefinement.directedOpenRefinement C) k ⟶ FamilyOpenCover.overOpenCoverObject T C k.1 :=
  Over.homMk (Directed.OpenRefinement.directedOpenRefinement_toMember C k)
    ((Category.assoc _ _ _).symm.trans
      (congrArg (fun a => a ≫ T.hom) (Directed.OpenRefinement.directedOpenRefinement_toMember_map C k)))

theorem directedRefinementOverMap_base (k : (Directed.OpenRefinement.directedOpenRefinement C).I₀) :
    directedRefinementOverMap T C k ≫ FamilyOpenCover.overOpenCoverMap T C k.1 =
      FamilyOpenCover.overOpenCoverMap T (Directed.OpenRefinement.directedOpenRefinement C) k := by
  apply Over.OverMorphism.ext
  exact Directed.OpenRefinement.directedOpenRefinement_toMember_map C k

/-- 相互匹配的局部嵌入族在两个覆盖成员上方的每个公共测试概形上都相符。 -/
structure EmbeddedFamilyMatchingData where
  family : ∀ i, Closed.Families.FlatClosedFamily (FamilyFunctor.embeddedFamilyAmbient P (FamilyOpenCover.overOpenCoverObject T C i))
  compatible : ∀ {V : Over S} (i j : C.I₀)
    (f : V ⟶ FamilyOpenCover.overOpenCoverObject T C i) (h : V ⟶ FamilyOpenCover.overOpenCoverObject T C j),
    f ≫ FamilyOpenCover.overOpenCoverMap T C i = h ≫ FamilyOpenCover.overOpenCoverMap T C j →
      (FamilyFunctor.embeddedFlatFamilyFunctor P).map f.op (family i) =
        (FamilyFunctor.embeddedFlatFamilyFunctor P).map h.op (family j)

variable {P T C}

/-- 直接用平坦族表述限制的函子性。 -/
theorem embeddedFlatFamily_pullback_comp {V W Z : Over S} (f : V ⟶ W) (h : W ⟶ Z)
    (F : Closed.Families.FlatClosedFamily (FamilyFunctor.embeddedFamilyAmbient P Z)) :
    (FamilyFunctor.embeddedFlatFamilyFunctor P).map (f ≫ h).op F =
      (FamilyFunctor.embeddedFlatFamilyFunctor P).map f.op ((FamilyFunctor.embeddedFlatFamilyFunctor P).map h.op F) := by
  apply Closed.Families.FlatClosedFamily.ext
  change F.ideal.comap (FamilyFunctor.embeddedFamilyAmbientMap P (f ≫ h)) =
    (F.ideal.comap (FamilyFunctor.embeddedFamilyAmbientMap P h)).comap (FamilyFunctor.embeddedFamilyAmbientMap P f)
  rw [PullbackIdentity.embeddedFamilyAmbientMap_comp, Scheme.IdealSheafData.comap_comp]

/-- 任意覆盖上的一个匹配族在其有向加细上给出相容的族。 -/
def EmbeddedFamilyMatchingData.refinement (D : EmbeddedFamilyMatchingData P T C) :
    FamilyDescentData.EmbeddedFamilyDescentData P T (Directed.OpenRefinement.directedOpenRefinement C) where
  family k := (FamilyFunctor.embeddedFlatFamilyFunctor P).map (directedRefinementOverMap T C k).op (D.family k.1)
  compatible {i j} f := by
    let a := CoverComparisons.overOpenCoverTransition T (Directed.OpenRefinement.directedOpenRefinement C) f
    let qᵢ := directedRefinementOverMap T C i
    let qⱼ := directedRefinementOverMap T C j
    have he : (a ≫ qⱼ) ≫ FamilyOpenCover.overOpenCoverMap T C j.1 = qᵢ ≫ FamilyOpenCover.overOpenCoverMap T C i.1 :=
      (Category.assoc _ _ _).trans
        ((congrArg (fun b => a ≫ b) (directedRefinementOverMap_base T C j)).trans
          ((CoverComparisons.overOpenCoverTransition_map T (Directed.OpenRefinement.directedOpenRefinement C) f).trans
            (directedRefinementOverMap_base T C i).symm))
    exact (embeddedFlatFamily_pullback_comp a qⱼ (D.family j.1)).symm.trans
      (D.compatible j.1 i.1 (a ≫ qⱼ) qᵢ he)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Embedded.FamilyMatching
