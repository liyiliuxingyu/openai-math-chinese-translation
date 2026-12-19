import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ClosedFamily.LocalEquality
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 在开覆盖上检验相等性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 由理想定义的族由它们在任意开覆盖上的限制确定。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u v

variable {X S : Scheme.{u}}

/-- 对任意开覆盖，理想层的相等性都是局部性质。 -/
theorem ClosedFamily.OpenEquality.ideal_eq_of_open_cover (C : Scheme.OpenCover.{v} X)
    (I J : X.IdealSheafData) (h : ∀ i, I.comap (C.f i) = J.comap (C.f i)) : I = J := by
  apply ClosedFamily.LocalEquality.ideal_eq_of_affine_cover C.affineRefinement
  intro i
  change I.comap ((C.X i.1).affineCover.f i.2 ≫ C.f i.1) =
    J.comap ((C.X i.1).affineCover.f i.2 ≫ C.f i.1)
  rw [Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp, h i.1]

/-- 具体的平坦闭族由它在环境概形任意开覆盖上的限制确定。 -/
theorem Closed.Families.FlatClosedFamily.ext_on_open_cover {P : Over S} (F G : Closed.Families.FlatClosedFamily P)
    (C : Scheme.OpenCover.{v} P.left)
    (h : ∀ i, F.ideal.comap (C.f i) = G.ideal.comap (C.f i)) : F = G :=
  Closed.Families.FlatClosedFamily.ext (ClosedFamily.OpenEquality.ideal_eq_of_open_cover C F.ideal G.ideal h)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
