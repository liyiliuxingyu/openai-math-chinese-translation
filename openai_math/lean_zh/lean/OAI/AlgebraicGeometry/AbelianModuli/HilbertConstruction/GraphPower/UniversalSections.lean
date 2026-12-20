import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Section.FamilyBaseChange
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ProperFlat.SectionFiberCriterion
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.CanonicalGraph.FieldSectionIsomorphism
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 万有完备的截面族 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 在诺特仿射驯基概形上，典范图像丛正次幂的一个完备截面族
在所有仿射测试概形上都保持完备。这里用到图像幂在域上作
基变换时的实际比较。 -/
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {S : Scheme.{u}} [IsAffine S] [IsNoetherianRing Γ(S, ⊤)]
variable {g N : ℕ} {δ : Fin g → ℕ} (A : PolarizationData.PolarizedAbelianWithFullLevel g δ N S)

theorem PolarizationData.PolarizedAbelianWithFullLevel.graphPower_completeSections_universal
    (hN : 3 ≤ N) (hunit : IsUnit (N : Γ(S, ⊤))) (m : ℕ) (hm : 0 < m)
    {r : ℕ} (s : Fin r → (Line.Bundles.structureModule A.abelian.scheme.left ⟶ (A.graphBundle.tensorPower m).sheaf))
    (hs : Function.Bijective (Coefficient.SectionFrameCriterion.coefficientSectionLinearCombination A.abelian.scheme.hom.appTop.hom
      (A.graphBundle.tensorPower m).sheaf s)) :
    Universal.SectionCompletenessOpen.UniversallyCompleteSectionFamily A.abelian.scheme.hom (A.graphBundle.tensorPower m).sheaf s (𝟙 S) := by
  apply (ProperFlat.SectionFiberCriterion.properFlat_universalSectionCompleteness_iff_geometric A.abelian.scheme.hom
    (A.graphBundle.tensorPower m) s (𝟙 S)).mpr
  intro K _ b
  have ht := A.graphBundle_positivePower_fieldSectionTensorComparison_bijective hN hunit m hm b
  have hc := Section.FamilyBaseChange.completeSectionFamily_pullback_of_tensor_bijective
    (B := Affine.TensorSectionComparison.morphismGlobalAlgebra b) (pullback.fst A.abelian.scheme.hom b)
    A.abelian.scheme.hom.appTop.hom (A.graphBundle.tensorPower m).sheaf
    (pullback.snd A.abelian.scheme.hom b).appTop.hom
    (Affine.TensorSectionComparison.cartesianGlobalCoefficient_compatibility (IsPullback.of_hasPullback A.abelian.scheme.hom b)) s hs ht
  exact hc

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
