import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ClosedFamily.OpenEquality
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Embedded.FamilyFunctor
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 族的开覆盖 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Embedded.FamilyOpenCover

noncomputable section

/-! 嵌入平坦族对测试概形的开覆盖满足分离性。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u v

variable {S : Scheme.{u}}

/-- 测试概形的覆盖中的每个成员本身也是原底概形上的测试概形。 -/
def overOpenCoverObject (T : Over S) (C : Scheme.OpenCover.{v} T.left) (i : C.I₀) : Over S :=
  Over.mk (C.f i ≫ T.hom)

/-- 把覆盖态射视为测试概形之间的态射。 -/
def overOpenCoverMap (T : Over S) (C : Scheme.OpenCover.{v} T.left) (i : C.I₀) :
    overOpenCoverObject T C i ⟶ T := Over.homMk (C.f i) rfl

/-- 对测试概形的开覆盖作基变换，得到其环境族的相应开覆盖。 -/
def embeddedAmbientOpenCover (P T : Over S) (C : Scheme.OpenCover.{v} T.left) :
    Scheme.OpenCover.{v} (FamilyFunctor.embeddedFamilyAmbient P T).left :=
  Scheme.Cover.copy (C.pullback₁ (FamilyFunctor.embeddedFamilyAmbient P T).hom) C.I₀
    (fun i => (FamilyFunctor.embeddedFamilyAmbient P (overOpenCoverObject T C i)).left)
    (fun i => FamilyFunctor.embeddedFamilyAmbientMap P (overOpenCoverMap T C i)) (Equiv.refl _)
    (fun i => (FamilyFunctor.embeddedFamilyAmbient_isPullback P (overOpenCoverMap T C i)).isoPullback)
    (fun i => (FamilyFunctor.embeddedFamilyAmbient_isPullback P (overOpenCoverMap T C i)).isoPullback_hom_fst.symm)

/-- 在测试概形的一个开覆盖上相同的嵌入平坦族在整体上相同。 -/
theorem embeddedFlatFamily_eq_of_open_cover {P T : Over S}
    (C : Scheme.OpenCover.{v} T.left)
    (F G : Closed.Families.FlatClosedFamily (FamilyFunctor.embeddedFamilyAmbient P T))
    (h : ∀ i, (FamilyFunctor.embeddedFlatFamilyFunctor P).map (overOpenCoverMap T C i).op F =
      (FamilyFunctor.embeddedFlatFamilyFunctor P).map (overOpenCoverMap T C i).op G) : F = G := by
  apply Closed.Families.FlatClosedFamily.ext_on_open_cover F G (embeddedAmbientOpenCover P T C)
  intro i
  exact congrArg Closed.Families.FlatClosedFamily.ideal (h i)

/-- 嵌入平坦族预层中的相等性是底概形上的局部性质。 -/
theorem embeddedFlatFamily_eq_iff_on_open_cover {P T : Over S}
    (C : Scheme.OpenCover.{v} T.left)
    (F G : Closed.Families.FlatClosedFamily (FamilyFunctor.embeddedFamilyAmbient P T)) :
    F = G ↔ ∀ i, (FamilyFunctor.embeddedFlatFamilyFunctor P).map (overOpenCoverMap T C i).op F =
      (FamilyFunctor.embeddedFlatFamilyFunctor P).map (overOpenCoverMap T C i).op G :=
  ⟨fun h _ => congrArg _ h, embeddedFlatFamily_eq_of_open_cover C F G⟩

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Embedded.FamilyOpenCover
