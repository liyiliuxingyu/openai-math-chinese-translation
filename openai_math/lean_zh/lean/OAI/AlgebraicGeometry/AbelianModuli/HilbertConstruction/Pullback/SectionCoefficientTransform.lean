import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Section.CoefficientTransformations
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 截面系数变换 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Pullback.SectionCoefficientTransform

noncomputable section

/-! 实际截面的线性组合与任意概形拉回交换，
其中系数同态与整体函数上的映射复合。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped BigOperators
universe u v w
variable {X Y : Scheme.{u}} (f : Y ⟶ X) (M : X.Modules)

def sectionPullbackAddHom :
    (Line.Bundles.structureModule X ⟶ M) →+ (Line.Bundles.structureModule Y ⟶ (Scheme.Modules.pullback f).obj M) where
  toFun s := Ample.LineBundles.pullbackSection f s
  map_zero' := by simp only [Ample.LineBundles.pullbackSection, Functor.map_zero, CategoryTheory.Limits.comp_zero]
  map_add' := Section.NonvanishingAddition.pullbackSection_add f

theorem coefficientSectionCombination_pullback {R : Type u} [CommRing R]
    (c : R →+* Γ(X, ⊤)) {ι : Type v} (s : ι → (Line.Bundles.structureModule X ⟶ M)) (a : ι →₀ R) :
    Ample.LineBundles.pullbackSection f (Section.CoefficientTransformations.coefficientSectionCombination c M s a) =
      Section.CoefficientTransformations.coefficientSectionCombination (f.appTop.hom.comp c) ((Scheme.Modules.pullback f).obj M)
        (fun i => Ample.LineBundles.pullbackSection f (s i)) a := by
  rw [Section.CoefficientTransformations.coefficientSectionCombination_sum, Section.CoefficientTransformations.coefficientSectionCombination_sum]
  change sectionPullbackAddHom f M (∑ i ∈ a.support, Scalar.SectionValues.scalarSection (c (a i)) (s i)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact Coefficient.RingSectionBasis.pullbackSection_scalarSection f (c (a i)) (s i)

theorem transformSectionFamily_pullback {R : Type u} [CommRing R]
    (c : R →+* Γ(X, ⊤)) {ι : Type v} {κ : Type w}
    (s : ι → (Line.Bundles.structureModule X ⟶ M)) (T : (κ →₀ R) →ₗ[R] (ι →₀ R)) (j : κ) :
    Ample.LineBundles.pullbackSection f (Section.CoefficientTransformations.transformSectionFamily c M s T j) =
      Section.CoefficientTransformations.transformSectionFamily (f.appTop.hom.comp c) ((Scheme.Modules.pullback f).obj M)
        (fun i => Ample.LineBundles.pullbackSection f (s i)) T j :=
  coefficientSectionCombination_pullback f M c s _

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Pullback.SectionCoefficientTransform
