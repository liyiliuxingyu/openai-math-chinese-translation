import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Rational.DivisorPolarization
import OAI.AlgebraicGeometry.Picard.ThetaConstruction.RelativeDifferenceBundle
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Tensor.InverseIdentification
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 平移除子极化 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 实际的平移商诱导出在单位元处归一化的原线丛。
将该线丛与原始图像幂轨迹使用的零截面归一化作比较，
并组装出其除子的原极化。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.Limits
open _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.CartesianMonoidalCategory
open scoped _root_.CategoryTheory.MonObj _root_.CategoryTheory.Obj

/-- 两种实际的归一化仅在构造从基底拉回的线丛的
张量逆时有所不同。 -/
def Rational.TranslationDivisorPolarization.identityNormalizationComparison
    {S : Scheme} {g : ℕ} (A : Abelian.Schemes.AbelianScheme g S) (L : Line.Bundles.LineBundle A.scheme.left) :
    (Picard.ThetaConstruction.RelativeDifferenceBundle.Geometric.identityNormalizedLine A L).sheaf ≅ (A.zeroNormalizedBundle L).sheaf := by
  let B := L.pullback η[A.scheme].left
  let M := B.pullback A.scheme.hom
  let R := B.reciprocalFrameBundle.pullback A.scheme.hom
  let eMR : (M.tensor R).sheaf ≅ Line.Bundles.structureModule A.scheme.left :=
    (Line.Bundles.LineBundle.tensorBaseChangeIso A.scheme.hom B B.reciprocalFrameBundle).symm ≪≫
      (Scheme.Modules.pullback A.scheme.hom).mapIso B.tensorReciprocalFrameIso ≪≫
      Line.Bundles.structureModulePullbackIso A.scheme.hom
  let e : (Picard.Homomorphisms.LineBundleDual.Construction.lineBundleDual M).sheaf ≅ R.sheaf :=
    Classical.choice (Line.Bundles.LineBundle.iso_of_common_tensor_inverse
      (Picard.Homomorphisms.LineBundleDual.Construction.lineBundleDual M) R M
      ⟨Picard.Homomorphisms.LineBundleEvaluation.Construction.lineBundleEvaluationIso M⟩ ⟨eMR⟩)
  exact Tensor.ProductSheaf.tensorModuleCongr (Iso.refl L.sheaf) e

/-- 直接由实际的平移商给出的庞加莱丛拉回同构
恢复归一化的诱导公式。 -/
def Rational.TranslationDivisorPolarization.translationDifferenceNormalizedInducingFormula
    {S : Scheme} {g : ℕ} {A : Abelian.Schemes.AbelianScheme g S}
    (D : Dual.Data.DualAbelianData A) (m : A.scheme ⟶ D.abelian.scheme)
    (L : Line.Bundles.LineBundle A.scheme.left)
    (recover : (D.poincare.pullback (m ⊗ₘ 𝟙 A.scheme).left).sheaf ≅
      (Picard.ThetaConstruction.RelativeDifferenceBundle.Geometric.relativeDifferenceBundle A L).sheaf) :
    (((D.poincareAt m).tensor
      ((A.zeroNormalizedBundle L).pullback (fst A.scheme A.scheme).left)).tensor
      ((A.zeroNormalizedBundle L).pullback (snd A.scheme A.scheme).left)).sheaf ≅
        ((A.zeroNormalizedBundle L).pullback μ[A.scheme].left).sheaf := by
  let N := Picard.ThetaConstruction.RelativeDifferenceBundle.Geometric.identityNormalizedLine A L
  have r : (D.poincareAt m).sheaf ≅ (Picard.ThetaConstruction.RelativeDifferenceBundle.Geometric.relativeDifferenceBundle A L).sheaf := by
    rw [tensorHom_id] at recover
    exact recover
  let e : (((D.poincareAt m).tensor (N.pullback (fst A.scheme A.scheme).left)).tensor
      (N.pullback (snd A.scheme A.scheme).left)).sheaf ≅ (N.pullback μ[A.scheme].left).sheaf :=
    Tensor.ProductSheaf.tensorModuleCongr (Tensor.ProductSheaf.tensorModuleCongr r (Iso.refl _)) (Iso.refl _) ≪≫
      (Picard.ThetaConstruction.RelativeDifferenceBundle.Geometric.relativeDifferenceBundle_formula A L).some
  exact Rational.DivisorPolarization.inducingFormulaLineIso D m (Rational.TranslationDivisorPolarization.identityNormalizationComparison A L) e

/-- 实际的平移商和原始的图像比较在相应的基底上给出
原极化，这里的基底定义在有理数域上。 -/
def PolarizationData.Polarization.ofAmpleTranslationDivisor
    {S : Scheme} {g : ℕ} {A : Abelian.Schemes.AbelianScheme g S}
    (D : Dual.Data.DualAbelianData A) (p : Abelian.Schemes.AbelianScheme.Isogeny A D.abelian)
    (δ : Fin g → ℕ) (hδ : p.HasPolarizationType δ)
    (qS : S ⟶ Spec (.of ℚ)) (d : ℕ) (hd : 0 < d)
    (m : A.scheme ⟶ D.abelian.scheme) (L : Line.Bundles.LineBundle A.scheme.left)
    (hL : L.IsAmple)
    (recover : (D.poincare.pullback (m ⊗ₘ 𝟙 A.scheme).left).sheaf ≅
      (Picard.ThetaConstruction.RelativeDifferenceBundle.Geometric.relativeDifferenceBundle A L).sheaf)
    (hp : A.multiplication (2 * d) ≫ p.hom = m)
    (eG : (A.zeroNormalizedBundle L).sheaf ≅
      ((PoincareGraph.Bundles.poincareGraphBundle D p.hom).tensorPower d).sheaf) : PolarizationData.Polarization D δ :=
  PolarizationData.Polarization.ofAmpleNormalizedRationalDivisorGraphPower D p δ hδ qS d hd m L hL
    (Rational.TranslationDivisorPolarization.translationDifferenceNormalizedInducingFormula D m L recover) hp eG

/-- 这一形式与任意测试概形上的原始图像幂参数匹配，
且只对原仿射基底上的线丛要求丰沛性。 -/
def PolarizationData.Polarization.ofBaseChangedAmpleTranslationDivisor
    {S T : Scheme} [IsAffine S] {g : ℕ} {A : Abelian.Schemes.AbelianScheme g S}
    (D : Dual.Data.DualAbelianData A) (b : T ⟶ S)
    (p : Abelian.Schemes.AbelianScheme.Isogeny (A.pullback b) (D.abelian.pullback b))
    (δ : Fin g → ℕ) (hδ : p.HasPolarizationType δ)
    (qS : S ⟶ Spec (.of ℚ)) (d : ℕ) (hd : 0 < d)
    (m : A.scheme ⟶ D.abelian.scheme) (L : Line.Bundles.LineBundle A.scheme.left)
    (hL : L.IsAmple)
    (recover : (D.poincare.pullback (m ⊗ₘ 𝟙 A.scheme).left).sheaf ≅
      (Picard.ThetaConstruction.RelativeDifferenceBundle.Geometric.relativeDifferenceBundle A L).sheaf)
    (hp : (A.pullback b).multiplication (2 * d) ≫ p.hom = (Over.pullback b).map m)
    (eG : ((A.zeroNormalizedBundle L).pullback (pullback.fst A.scheme.hom b)).sheaf ≅
      ((PoincareGraph.Bundles.poincareGraphBundle (D.pullback b) p.hom).tensorPower d).sheaf) :
    PolarizationData.Polarization (D.pullback b) δ :=
  PolarizationData.Polarization.ofBaseChangedNormalizedRationalDivisorGraphPower D b p δ hδ qS d hd m L hL
    (Rational.TranslationDivisorPolarization.translationDifferenceNormalizedInducingFormula D m L recover) hp eG

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
