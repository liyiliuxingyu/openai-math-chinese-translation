import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Grassmann.OverlapSchemes
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Grassmann.PermutationTransitions
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 交叠函子 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Grassmann.OverlapFunctor

noncomputable section

/-! 所表示的交叠函子及其到商坐标图函子的自然包含。 -/

open _root_.CategoryTheory

universe u

variable (R : Type u) [CommRing R] {k l : ℕ} (τ : Equiv.Perm (Fin k ⊕ Fin l))

/-- 对定义交叠部分各点的商作标量扩张时，这些点构成函子。 -/
def grassmannOverlapFunctor : CommAlgCat.{u} R ⥤ Type u where
  obj A := LocalizationChartParameters.GrassmannOverlapPoint τ A
  map f := TypeCat.ofHom (fun c => ⟨Charts.GrassmannChart.map f.hom.toRingHom c.val,
    Charts.GrassmannChart.overlap_map f.hom.toRingHom c.val τ c.property⟩)
  map_id A := by
    apply ConcreteCategory.hom_ext
    intro c
    exact Subtype.ext (Charts.GrassmannChart.map_id c.val)
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro c
    exact Subtype.ext (Charts.GrassmannChart.map_comp f.hom.toRingHom g.hom.toRingHom c.val)

/-- 遗忘交叠条件是自然的。 -/
def grassmannOverlapForget : grassmannOverlapFunctor R τ ⟶ ChartRepresentability.grassmannChartFunctor R k l where
  app _ := TypeCat.ofHom Subtype.val
  naturality _ _ _ := rfl

/-- 局部化的多项式坐标代数余表示交叠函子。 -/
def grassmannOverlapCorepresentable :
    (grassmannOverlapFunctor R τ).CorepresentableBy (OverlapSchemes.grassmannOverlapCoordinateAlgebra R τ) where
  homEquiv :=
    { toFun := fun f => LocalizationChartParameters.grassmannOverlapAlgHomEquiv R τ _ f.hom
      invFun := fun c => CommAlgCat.ofHom ((LocalizationChartParameters.grassmannOverlapAlgHomEquiv R τ _).symm c)
      left_inv := fun f => by
        apply CommAlgCat.hom_ext
        exact (LocalizationChartParameters.grassmannOverlapAlgHomEquiv R τ _).symm_apply_apply f.hom
      right_inv := fun c => (LocalizationChartParameters.grassmannOverlapAlgHomEquiv R τ _).apply_symm_apply c }
  homEquiv_comp g f := by
    apply Subtype.ext
    exact Charts.GrassmannChart.polynomialEquiv_naturality g.hom
      (f.hom.comp (Algebra.algHom R (MvPolynomial (Fin k × Fin l) R)
        (Localization.Away (Chart.OverlapDeterminants.chartOverlapPolynomial R τ))))

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Grassmann.OverlapFunctor
