import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Grassmann.ChartMaps
import Mathlib.CategoryTheory.Yoneda
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 坐标图的可表性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Grassmann.ChartRepresentability

noncomputable section

/-! 每张有限自由商坐标图都由其多项式坐标代数余表示。 -/

open _root_.CategoryTheory

universe u

variable (R : Type u) [CommRing R] (k l : ℕ)

/-- 商坐标图的点函子，其中对定义这些点的核作标量扩张。 -/
def grassmannChartFunctor : CommAlgCat.{u} R ⥤ Type u where
  obj A := Charts.GrassmannChart A (Fin l → A) k
  map f := TypeCat.ofHom (Charts.GrassmannChart.map f.hom.toRingHom)
  map_id A := by
    apply ConcreteCategory.hom_ext
    intro c
    exact Charts.GrassmannChart.map_id c
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro c
    exact Charts.GrassmannChart.map_comp f.hom.toRingHom g.hom.toRingHom c

/-- 坐标图的坐标代数对矩形矩阵的每个元素都有一个对应的变量。 -/
def grassmannChartCoordinateAlgebra : CommAlgCat.{u} R :=
  CommAlgCat.of R (MvPolynomial (Fin k × Fin l) R)

/-- 一张坐标图的多项式坐标代数的精确泛性质。 -/
def grassmannChartCorepresentable :
    (grassmannChartFunctor R k l).CorepresentableBy (grassmannChartCoordinateAlgebra R k l) where
  homEquiv :=
    { toFun := fun f => PolynomialCoordinates.grassmannChartPolynomialEquiv f.hom
      invFun := fun c => CommAlgCat.ofHom (PolynomialCoordinates.grassmannChartPolynomialEquiv.symm c)
      left_inv := fun f => by
        apply CommAlgCat.hom_ext
        exact PolynomialCoordinates.grassmannChartPolynomialEquiv.symm_apply_apply f.hom
      right_inv := fun c => PolynomialCoordinates.grassmannChartPolynomialEquiv.apply_symm_apply c }
  homEquiv_comp g f := Charts.GrassmannChart.polynomialEquiv_naturality g.hom f.hom

/-- 坐标图中的每个点都由唯一的以坐标图的坐标代数为定义域的映射给出。 -/
theorem grassmannChart_existsUnique_parameter (A : CommAlgCat.{u} R)
    (c : Charts.GrassmannChart A (Fin l → A) k) :
    ∃! f : grassmannChartCoordinateAlgebra R k l ⟶ A,
      (grassmannChartCorepresentable R k l).homEquiv f = c := by
  let e := (grassmannChartCorepresentable R k l).homEquiv (Y := A)
  refine ⟨e.symm c, e.apply_symm_apply c, ?_⟩
  intro f hf
  exact e.injective (hf.trans (e.apply_symm_apply c).symm)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Grassmann.ChartRepresentability
