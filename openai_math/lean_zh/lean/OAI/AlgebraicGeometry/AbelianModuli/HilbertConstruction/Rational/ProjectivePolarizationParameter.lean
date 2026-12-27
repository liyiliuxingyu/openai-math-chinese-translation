import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Rational.ProjectiveDual
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Rational.PolarizationParameter
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Level.BaseChange
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 射影极化参数 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Rational.ProjectivePolarizationParameter.RationalProjectivePolarizationLocus

noncomputable section

/-! 设基底是有理数域上的诺特仿射概形。带丰沛线丛的射影阿贝尔概形
具有实际的有理数域上的极化参数。对偶及其诱导同源
来自丰沛线丛的平移商。该参数在每个测试概形上
对原来的除子、核类型和图像幂条件
进行分类。 -/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
open _root_.CategoryTheory.MonoidalCategory

variable {R : Type} [CommRing R] [IsNoetherianRing R] {g : ℕ}
    (A : Abelian.Schemes.AbelianScheme g (Spec (.of R))) (P : Projective.ProjectivePresentations.ProjectivePresentation A.scheme)
    (L : Line.Bundles.LineBundle A.scheme.left) (qS : Spec (.of R) ⟶ Spec (.of ℚ)) (hL : L.IsAmple)

/-- 选取除以丰沛线丛的整个平移核所得的实际商。 -/
def translationQuotient : Ample.TranslationQuotient.AmpleTranslationQuotient A L P :=
  Classical.choice (Ample.TranslationQuotient.ampleTranslationQuotient_nonempty A L P qS hL)

/-- 它的庞加莱丛和对偶表示原来的皮卡问题。 -/
def dualData : Dual.Data.DualAbelianData A :=
  (translationQuotient A P L qS hL).dualData qS hL

def inducingIsogeny : Abelian.Schemes.AbelianScheme.Isogeny A (RationalProjectivePolarizationLocus.dualData A P L qS hL).abelian :=
  (translationQuotient A P L qS hL).dualIsogeny qS hL

instance inducingIsogeny_etale : Etale (inducingIsogeny A P L qS hL).hom.left :=
  (translationQuotient A P L qS hL).dualIsogeny_etale qS hL

def inducingPoincareRecovery :
    ((RationalProjectivePolarizationLocus.dualData A P L qS hL).poincare.pullback
      ((inducingIsogeny A P L qS hL).hom ⊗ₘ 𝟙 A.scheme).left).sheaf ≅
        (Picard.ThetaConstruction.RelativeDifferenceBundle.Geometric.relativeDifferenceBundle A L).sheaf :=
  (translationQuotient A P L qS hL).dualPoincareRecovery qS hL

variable (d : ℕ) (hd : 0 < d) (δ : Fin g → ℕ) (hδ : ∀ i, 0 < δ i)

/-- 实际的除法、图像标架和原来的核类型所确定的轨迹。 -/
def parameter : Over (Spec (.of R)) :=
  PolarizationParameter.RationalPolarizationLocus.parameter (RationalProjectivePolarizationLocus.dualData A P L qS hL) (inducingIsogeny A P L qS hL)
    qS d hd P L δ hδ

instance parameter_locallyOfFiniteType :
    LocallyOfFiniteType (parameter A P L qS hL d hd δ hδ).hom :=
  PolarizationParameter.RationalPolarizationLocus.parameter_locallyOfFiniteType
    (RationalProjectivePolarizationLocus.dualData A P L qS hL) (inducingIsogeny A P L qS hL) qS d hd P L δ hδ

instance parameter_quasiCompact : QuasiCompact (parameter A P L qS hL d hd δ hδ).hom :=
  PolarizationParameter.RationalPolarizationLocus.parameter_quasiCompact
    (RationalProjectivePolarizationLocus.dualData A P L qS hL) (inducingIsogeny A P L qS hL) qS d hd P L δ hδ

instance parameter_mono : Mono (parameter A P L qS hL d hd δ hδ).hom :=
  PolarizationParameter.RationalPolarizationLocus.parameter_mono
    (RationalProjectivePolarizationLocus.dualData A P L qS hL) (inducingIsogeny A P L qS hL) qS d hd P L δ hδ

instance parameter_locallyNoetherian :
    IsLocallyNoetherian (parameter A P L qS hL d hd δ hδ).left :=
  PolarizationParameter.RationalPolarizationLocus.parameter_locallyNoetherian
    (RationalProjectivePolarizationLocus.dualData A P L qS hL) (inducingIsogeny A P L qS hL) qS d hd P L δ hδ

/-- 在原仿射基底之上的任意概形上进行分类。 -/
theorem parameter_hasPoint_iff (T : Over (Spec (.of R))) :
    Nonempty (T ⟶ parameter A P L qS hL d hd δ hδ) ↔
      ∃ p : Abelian.Schemes.AbelianScheme.Isogeny (A.pullback T.hom)
          ((RationalProjectivePolarizationLocus.dualData A P L qS hL).abelian.pullback T.hom),
        ((A.pullback T.hom).multiplication (2 * d) ≫ p.hom =
          (Over.pullback T.hom).map (inducingIsogeny A P L qS hL).hom) ∧
        p.HasPolarizationType δ ∧
        Nonempty (((A.zeroNormalizedBundle L).pullback (pullback.fst A.scheme.hom T.hom)).sheaf ≅
          ((PoincareGraph.Bundles.poincareGraphBundle ((RationalProjectivePolarizationLocus.dualData A P L qS hL).pullback T.hom) p.hom).tensorPower d).sheaf) :=
  PolarizationParameter.RationalPolarizationLocus.parameter_hasPoint_iff
    (RationalProjectivePolarizationLocus.dualData A P L qS hL) (inducingIsogeny A P L qS hL) qS d hd P L δ hδ T

def universalIsogeny :
    Abelian.Schemes.AbelianScheme.Isogeny (A.pullback (parameter A P L qS hL d hd δ hδ).hom)
      ((RationalProjectivePolarizationLocus.dualData A P L qS hL).abelian.pullback (parameter A P L qS hL d hd δ hδ).hom) :=
  PolarizationParameter.RationalPolarizationLocus.isogeny
    (RationalProjectivePolarizationLocus.dualData A P L qS hL) (inducingIsogeny A P L qS hL) qS d hd P L δ hδ

theorem universalIsogeny_division :
    (A.pullback (parameter A P L qS hL d hd δ hδ).hom).multiplication (2 * d) ≫
      (universalIsogeny A P L qS hL d hd δ hδ).hom =
        (Over.pullback (parameter A P L qS hL d hd δ hδ).hom).map
          (inducingIsogeny A P L qS hL).hom :=
  PolarizationParameter.RationalPolarizationLocus.isogeny_division
    (RationalProjectivePolarizationLocus.dualData A P L qS hL) (inducingIsogeny A P L qS hL) qS d hd P L δ hδ

theorem universalIsogeny_type :
    (universalIsogeny A P L qS hL d hd δ hδ).HasPolarizationType δ :=
  PolarizationParameter.RationalPolarizationLocus.isogeny_type
    (RationalProjectivePolarizationLocus.dualData A P L qS hL) (inducingIsogeny A P L qS hL) qS d hd P L δ hδ

def universalGraphPowerIso :
    ((A.zeroNormalizedBundle L).pullback
      (pullback.fst A.scheme.hom (parameter A P L qS hL d hd δ hδ).hom)).sheaf ≅
      ((PoincareGraph.Bundles.poincareGraphBundle
        ((RationalProjectivePolarizationLocus.dualData A P L qS hL).pullback (parameter A P L qS hL d hd δ hδ).hom)
        (universalIsogeny A P L qS hL d hd δ hδ).hom).tensorPower d).sheaf :=
  PolarizationParameter.RationalPolarizationLocus.universalIso
    (RationalProjectivePolarizationLocus.dualData A P L qS hL) (inducingIsogeny A P L qS hL) qS d hd P L δ hδ

/-- 泛除子具有原来的几何纤维正性。 -/
def polarization :
    PolarizationData.Polarization ((RationalProjectivePolarizationLocus.dualData A P L qS hL).pullback (parameter A P L qS hL d hd δ hδ).hom) δ :=
  PolarizationParameter.RationalPolarizationLocus.polarization
    (RationalProjectivePolarizationLocus.dualData A P L qS hL) (inducingIsogeny A P L qS hL) qS d hd P L δ hδ
    hL (inducingPoincareRecovery A P L qS hL)

def universalProjectivePresentation :
    Projective.ProjectivePresentations.ProjectivePresentation (A.pullback (parameter A P L qS hL d hd δ hδ).hom).scheme :=
  P.baseChange (parameter A P L qS hL d hd δ hδ).hom

/-- 通过通常的拉回保留给定的原有序满水平结构。 -/
def familyWithFullLevel {N : ℕ} (level : A.FullLevel N) :
    PolarizationData.PolarizedAbelianWithFullLevel g δ N (parameter A P L qS hL d hd δ hδ).left where
  abelian := A.pullback (parameter A P L qS hL d hd δ hδ).hom
  dual := (RationalProjectivePolarizationLocus.dualData A P L qS hL).pullback (parameter A P L qS hL d hd δ hδ).hom
  polarization := RationalProjectivePolarizationLocus.polarization A P L qS hL d hd δ hδ
  level := level.pullback (parameter A P L qS hL d hd δ hδ).hom

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Rational.ProjectivePolarizationParameter.RationalProjectivePolarizationLocus
