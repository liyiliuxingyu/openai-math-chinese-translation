import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Rational.TranslationDivisorPolarization
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Unit.DivisorPolarization
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 平移相除所得同态与极化 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 当图像指数的两倍可逆时，由平移商和未经处理的图像比较映射
恢复原来的极化。这里的构造保留任意测试概形，
包括可能非既约的情形。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.Limits
open _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.CartesianMonoidalCategory
open scoped _root_.CategoryTheory.MonObj _root_.CategoryTheory.Obj

/-- 当用作除数的整数可逆时，实际的平移商和未经处理的图像比较映射
给出原来的极化。 -/
def PolarizationData.Polarization.ofAmpleUnitTranslationDivisor
    {S : Scheme} {g : ℕ} {A : Abelian.Schemes.AbelianScheme g S}
    (D : Dual.Data.DualAbelianData A) (p : Abelian.Schemes.AbelianScheme.Isogeny A D.abelian)
    (δ : Fin g → ℕ) (hδ : p.HasPolarizationType δ)
    (d : ℕ) (hd : 0 < d) (hunit : IsUnit ((2 * d : ℕ) : Γ(S, ⊤)))
    (m : A.scheme ⟶ D.abelian.scheme) (L : Line.Bundles.LineBundle A.scheme.left)
    (hL : L.IsAmple)
    (recover : (D.poincare.pullback (m ⊗ₘ 𝟙 A.scheme).left).sheaf ≅
      (Picard.ThetaConstruction.RelativeDifferenceBundle.Geometric.relativeDifferenceBundle A L).sheaf)
    (hp : A.multiplication (2 * d) ≫ p.hom = m)
    (eG : (A.zeroNormalizedBundle L).sheaf ≅
      ((PoincareGraph.Bundles.poincareGraphBundle D p.hom).tensorPower d).sheaf) : PolarizationData.Polarization D δ :=
  PolarizationData.Polarization.ofAmpleNormalizedUnitDivisorGraphPower D p δ hδ d hd hunit m L hL
    (Rational.TranslationDivisorPolarization.translationDifferenceNormalizedInducingFormula D m L recover) hp eG

/-- 这一形式与任意测试概形上的原始图像幂参数相符，
仅要求原仿射基底上的线丛丰沛。 -/
def PolarizationData.Polarization.ofBaseChangedAmpleUnitTranslationDivisor
    {S T : Scheme} [IsAffine S] {g : ℕ} {A : Abelian.Schemes.AbelianScheme g S}
    (D : Dual.Data.DualAbelianData A) (b : T ⟶ S)
    (p : Abelian.Schemes.AbelianScheme.Isogeny (A.pullback b) (D.abelian.pullback b))
    (δ : Fin g → ℕ) (hδ : p.HasPolarizationType δ)
    (d : ℕ) (hd : 0 < d) (hunit : IsUnit ((2 * d : ℕ) : Γ(S, ⊤)))
    (m : A.scheme ⟶ D.abelian.scheme) (L : Line.Bundles.LineBundle A.scheme.left)
    (hL : L.IsAmple)
    (recover : (D.poincare.pullback (m ⊗ₘ 𝟙 A.scheme).left).sheaf ≅
      (Picard.ThetaConstruction.RelativeDifferenceBundle.Geometric.relativeDifferenceBundle A L).sheaf)
    (hp : (A.pullback b).multiplication (2 * d) ≫ p.hom = (Over.pullback b).map m)
    (eG : ((A.zeroNormalizedBundle L).pullback (pullback.fst A.scheme.hom b)).sheaf ≅
      ((PoincareGraph.Bundles.poincareGraphBundle (D.pullback b) p.hom).tensorPower d).sheaf) :
    PolarizationData.Polarization (D.pullback b) δ :=
  PolarizationData.Polarization.ofBaseChangedNormalizedUnitDivisorGraphPower D b p δ hδ d hd hunit m L hL
    (Rational.TranslationDivisorPolarization.translationDifferenceNormalizedInducingFormula D m L recover) hp eG

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
