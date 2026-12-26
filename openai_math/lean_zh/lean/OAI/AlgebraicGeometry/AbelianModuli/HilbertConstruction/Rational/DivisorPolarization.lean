import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.DividedPolarizationSymmetry
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.SymmetricAmpleGraphPositivity
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Abelian.ZeroNormalizedBundle
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LineBundle.PowerBaseChange
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Polarization.BiextensionPoincarePoint
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Multiplication.BaseChange
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Ample.PowerStability
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Relative.AmpleAffineTest
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Ample.AffineBaseChange
import OAI.AlgebraicGeometry.Quotients.FiniteDescent.LineTrivializationOf
import OAI.AlgebraicGeometry.Picard.PoincareBundle.Field.ProductBaseChange
import OAI.AlgebraicGeometry.Picard.PoincareBundle.PositiveFormulaAffineSquare
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 同态整除与极化 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 将有理数域上的诱导同态除以给定整数，若所得同态的图像线丛的幂是
归一化后的丰沛线丛，则该同态是一个极化。
这些构造保留原来的几何正性和核
类型，对任意测试概形的基变换也成立。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.Limits
open _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.CartesianMonoidalCategory
open scoped _root_.CategoryTheory.MonObj _root_.CategoryTheory.Obj
universe u

/-- 沿任意基变换拉回实际的诱导张量积公式。 -/
def Rational.DivisorPolarization.inducingFormulaBaseChangeIso
    {S T : Scheme.{u}} {g : ℕ} {A : Abelian.Schemes.AbelianScheme g S}
    (D : Dual.Data.DualAbelianData A) (m : A.scheme ⟶ D.abelian.scheme)
    (L : Line.Bundles.LineBundle A.scheme.left)
    (e : (((D.poincareAt m).tensor (L.pullback (fst A.scheme A.scheme).left)).tensor
      (L.pullback (snd A.scheme A.scheme).left)).sheaf ≅ (L.pullback μ[A.scheme].left).sheaf)
    (b : T ⟶ S) :
    let B := (A.pullback b).scheme
    let L' := L.pullback (pullback.fst A.scheme.hom b)
    ((((D.pullback b).poincareAt ((Over.pullback b).map m)).tensor
      (L'.pullback (fst B B).left)).tensor (L'.pullback (snd B B).left)).sheaf ≅
        (L'.pullback μ[B].left).sheaf := by
  let B := (A.pullback b).scheme
  let q : B.left ⟶ A.scheme.left := pullback.fst A.scheme.hom b
  let r : (B ⊗ B).left ⟶ (A.scheme ⊗ A.scheme).left :=
    Picard.PoincareBundle.Field.ProductBaseChange.productMap b A.scheme
  let Q := D.poincareAt m
  let R : Line.Bundles.LineBundle (B ⊗ B).left :=
    (D.pullback b).poincareAt ((Over.pullback b).map m)
  have hQ : Polarization.FiberComparison.polarizationBiextensionMap D m b =
      r ≫ (Picard.PicardSheaf.familySchemeFunctor A.scheme).map m := by
    have h := Picard.PoincareBundle.Field.ProductBaseChange.poincare_square b D m
    rw [tensorHom_id] at h
    exact h
  let eQ : R.sheaf ≅ (Scheme.Modules.pullback r).obj Q.sheaf :=
    Polarization.BiextensionPoincarePoint.polarizationBiextensionAt_poincareAtIso D m b ≪≫
      (Scheme.Modules.pullbackCongr hQ).app D.poincare.sheaf ≪≫
      (Scheme.Modules.pullbackComp r ((Picard.PicardSheaf.familySchemeFunctor A.scheme).map m)).symm.app
        D.poincare.sheaf
  let M := (L.pullback (fst A.scheme A.scheme).left).sheaf
  let N := (L.pullback (snd A.scheme A.scheme).left).sheaf
  let e₁ := Picard.PoincareBundle.PositiveFormulaAffineSquare.squareIso
    (fst B B).left q r (fst A.scheme A.scheme).left
    (Picard.PoincareBundle.Field.ProductBaseChange.first b A.scheme).symm L.sheaf
  let e₂ := Picard.PoincareBundle.PositiveFormulaAffineSquare.squareIso
    (snd B B).left q r (snd A.scheme A.scheme).left
    (Picard.PoincareBundle.Field.ProductBaseChange.second b A.scheme).symm L.sheaf
  exact Tensor.ProductSheaf.tensorModuleCongr
      (Tensor.ProductSheaf.tensorModuleCongr eQ e₁ ≪≫
        (Picard.Homomorphisms.SchemePullback.Construction.tensorModuleArbitraryPullbackIso r Q.sheaf M).symm) e₂ ≪≫
    (Picard.Homomorphisms.SchemePullback.Construction.tensorModuleArbitraryPullbackIso r (Tensor.ProductSheaf.tensorModule Q.sheaf M) N).symm ≪≫
    (Scheme.Modules.pullback r).mapIso e ≪≫
    Picard.PoincareBundle.PositiveFormulaAffineSquare.squareIso
      r μ[A.scheme].left μ[B].left q
      (Picard.PoincareBundle.Field.ProductBaseChange.multiplication b A.scheme) L.sheaf

/-- 沿实际的线丛同构传送诱导张量积公式。 -/
def Rational.DivisorPolarization.inducingFormulaLineIso
    {S : Scheme.{u}} {g : ℕ} {A : Abelian.Schemes.AbelianScheme g S}
    (D : Dual.Data.DualAbelianData A) (m : A.scheme ⟶ D.abelian.scheme)
    {L M : Line.Bundles.LineBundle A.scheme.left} (a : L.sheaf ≅ M.sheaf)
    (e : (((D.poincareAt m).tensor (L.pullback (fst A.scheme A.scheme).left)).tensor
      (L.pullback (snd A.scheme A.scheme).left)).sheaf ≅ (L.pullback μ[A.scheme].left).sheaf) :
    (((D.poincareAt m).tensor (M.pullback (fst A.scheme A.scheme).left)).tensor
      (M.pullback (snd A.scheme A.scheme).left)).sheaf ≅ (M.pullback μ[A.scheme].left).sheaf :=
  Tensor.ProductSheaf.tensorModuleCongr
    (Tensor.ProductSheaf.tensorModuleCongr (Iso.refl _)
      ((Scheme.Modules.pullback (fst A.scheme A.scheme).left).mapIso a.symm))
    ((Scheme.Modules.pullback (snd A.scheme A.scheme).left).mapIso a.symm) ≪≫
      e ≪≫ (Scheme.Modules.pullback μ[A.scheme].left).mapIso a

/-- 在域上，除去零点处的线丛因子保持丰沛性。 -/
theorem Rational.DivisorPolarization.zeroNormalizedBundle_isAmple_overField
    {K : Type u} [Field K] {g : ℕ} (A : Abelian.Schemes.AbelianScheme g (Spec (.of K)))
    (L : Line.Bundles.LineBundle A.scheme.left) (hL : L.IsAmple) :
    (A.zeroNormalizedBundle L).IsAmple := by
  let e : (A.zeroNormalizedBundle L).sheaf ≅ L.sheaf :=
    Line.Bundles.LineBundle.sectionNormalized_fixedIso A.scheme.hom η[A.scheme].left L
      (Quotients.FiniteDescent.LineTrivializationOf.Construction.LineTrivialization.pullback_trivial_over_field η[A.scheme].left L)
  exact hL.of_iso e.symm

/-- 图像比较给出丰沛的图像线丛，可除性
给出它的对称性。二者合起来给出原来的正性公式。 -/
theorem Rational.DivisorPolarization.positiveFormula_of_rational_divisor_graphPower
    {K : Type} [Field K] [IsAlgClosed K] {g : ℕ}
    {A : Abelian.Schemes.AbelianScheme g (Spec (.of K))}
    (D : Dual.Data.DualAbelianData A) (p : A.scheme ⟶ D.abelian.scheme) [IsMonHom p]
    (qK : Spec (.of K) ⟶ Spec (.of ℚ)) (d : ℕ) (hd : 0 < d)
    (m : A.scheme ⟶ D.abelian.scheme) (L : Line.Bundles.LineBundle A.scheme.left)
    (hL : L.IsAmple)
    (e : (((D.poincareAt m).tensor (L.pullback (fst A.scheme A.scheme).left)).tensor
      (L.pullback (snd A.scheme A.scheme).left)).sheaf ≅ (L.pullback μ[A.scheme].left).sheaf)
    (hp : A.multiplication (2 * d) ≫ p = m)
    (eG : (A.zeroNormalizedBundle L).sheaf ≅
      ((PoincareGraph.Bundles.poincareGraphBundle D p).tensorPower d).sheaf) :
    AbelianScheme.IsogenyQuotient.PositiveFormula.Construction.PositivePoincareFormula A.scheme (D.poincareAt p) := by
  have hG : (PoincareGraph.Bundles.poincareGraphBundle D p).IsAmple :=
    Line.Bundles.LineBundle.IsAmple.of_tensorPower d hd
      ((Rational.DivisorPolarization.zeroNormalizedBundle_isAmple_overField A L hL).of_iso eG)
  have hs : ∀ x y : A.scheme ⊗ A.scheme ⟶ A.scheme,
      D.poincarePairClass (A.scheme ⊗ A.scheme) (x ≫ p) y =
        D.poincarePairClass (A.scheme ⊗ A.scheme) (y ≫ p) x := by
    intro x y
    exact DividedPolarizationSymmetry.rational_divisor_pair_symmetric D p qK (2 * d)
      (Nat.mul_pos (by decide) hd) m L e hp x y
  let c : ℚ →+* K := (Scheme.ΓSpecIso (.of K)).hom.hom.comp
    (qK.appTop.hom.comp (Scheme.ΓSpecIso (.of ℚ)).inv.hom)
  let : Algebra ℚ K := c.toAlgebra
  let : CharZero K := Algebra.charZero_of_charZero ℚ K
  exact SymmetricAmpleGraphPositivity.positiveFormula_of_symmetric_ample_graph D p hs two_ne_zero hG

/-- 几何纤维上原来的正性条件，用到
诱导线丛的实际拉回及实际的图像比较。 -/
theorem Rational.DivisorPolarization.positiveOnGeometricFiber_of_rational_divisor_graphPower
    {S : Scheme} {g : ℕ} {A : Abelian.Schemes.AbelianScheme g S}
    (D : Dual.Data.DualAbelianData A) (p : A.scheme ⟶ D.abelian.scheme) [IsMonHom p]
    (qS : S ⟶ Spec (.of ℚ)) (d : ℕ) (hd : 0 < d)
    (m : A.scheme ⟶ D.abelian.scheme) (L : Line.Bundles.LineBundle A.scheme.left)
    (e : (((D.poincareAt m).tensor (L.pullback (fst A.scheme A.scheme).left)).tensor
      (L.pullback (snd A.scheme A.scheme).left)).sheaf ≅ (L.pullback μ[A.scheme].left).sheaf)
    (hp : A.multiplication (2 * d) ≫ p = m)
    (eG : (A.zeroNormalizedBundle L).sheaf ≅
      ((PoincareGraph.Bundles.poincareGraphBundle D p).tensorPower d).sheaf)
    (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S)
    (hL : (L.pullback (pullback.fst A.scheme.hom s)).IsAmple) :
    PolarizationData.PositiveOnGeometricFiber D p K s := by
  let B := A.pullback s
  let E := D.pullback s
  let p' : B.scheme ⟶ E.abelian.scheme := (Over.pullback s).map p
  let : IsMonHom p' :=
    Functor.map.instIsMonHom (F := Over.pullback s) (f := p) A.scheme D.abelian.scheme
  let m' : B.scheme ⟶ E.abelian.scheme := (Over.pullback s).map m
  let q : B.scheme.left ⟶ A.scheme.left := pullback.fst A.scheme.hom s
  let L' : Line.Bundles.LineBundle B.scheme.left := L.pullback q
  have hp' : B.multiplication (2 * d) ≫ p' = m' :=
    (congrArg (fun z : B.scheme ⟶ B.scheme => z ≫ p')
      (A.multiplication_baseChange s (2 * d)).symm).trans
        (((Over.pullback s).map_comp (A.multiplication (2 * d)) p).symm.trans
          (congrArg (Over.pullback s).map hp))
  let eG' : (B.zeroNormalizedBundle L').sheaf ≅
      ((PoincareGraph.Bundles.poincareGraphBundle E p').tensorPower d).sheaf :=
    (A.zeroNormalizedBundle_baseChangeIso L s).symm ≪≫
      (Scheme.Modules.pullback q).mapIso eG ≪≫
      (PoincareGraph.Bundles.poincareGraphBundle D p).powerBaseChangeIso q d ≪≫
      (TensorPower.Maps.tensorPowerFunctor _ d).mapIso (PoincareGraph.Bundles.poincareGraphBundle_baseChangeIso D p s).symm
  have hpos := Rational.DivisorPolarization.positiveFormula_of_rational_divisor_graphPower E p' (s ≫ qS) d hd
    m' L' hL (Rational.DivisorPolarization.inducingFormulaBaseChangeIso D m L e s) hp' eG'
  exact Picard.PoincareBundle.PositiveFormulaIsomorphism.of_iso B.scheme
    (E.poincareAt p') (PolarizationData.polarizationBiextensionAt D p s)
    (Polarization.BiextensionPoincarePoint.polarizationBiextensionAt_poincareAtIso D p s) hpos

/-- 由原来的同源及核类型构造原极化，
其中的正性由相对丰沛的图像线丛幂推出。 -/
def PolarizationData.Polarization.ofRationalDivisorGraphPower
    {S : Scheme} {g : ℕ} {A : Abelian.Schemes.AbelianScheme g S}
    (D : Dual.Data.DualAbelianData A) (p : Abelian.Schemes.AbelianScheme.Isogeny A D.abelian)
    (δ : Fin g → ℕ) (hδ : p.HasPolarizationType δ)
    (qS : S ⟶ Spec (.of ℚ)) (d : ℕ) (hd : 0 < d)
    (m : A.scheme ⟶ D.abelian.scheme) (L : Line.Bundles.LineBundle A.scheme.left)
    (hL : L.IsRelativelyAmple A.scheme.hom)
    (e : (((D.poincareAt m).tensor (L.pullback (fst A.scheme A.scheme).left)).tensor
      (L.pullback (snd A.scheme A.scheme).left)).sheaf ≅ (L.pullback μ[A.scheme].left).sheaf)
    (hp : A.multiplication (2 * d) ≫ p.hom = m)
    (eG : (A.zeroNormalizedBundle L).sheaf ≅
      ((PoincareGraph.Bundles.poincareGraphBundle D p.hom).tensorPower d).sheaf) : PolarizationData.Polarization D δ where
  isogeny := p
  kernelType := hδ
  positive K _ _ s := Rational.DivisorPolarization.positiveOnGeometricFiber_of_rational_divisor_graphPower
    D p.hom qS d hd m L e hp eG K s
      (hL.isAmple_after_affine_cartesian (IsPullback.of_hasPullback A.scheme.hom s))

/-- 在有理数域上的任意基底上，绝对丰沛性也已足够。 -/
def PolarizationData.Polarization.ofAmpleRationalDivisorGraphPower
    {S : Scheme} {g : ℕ} {A : Abelian.Schemes.AbelianScheme g S}
    (D : Dual.Data.DualAbelianData A) (p : Abelian.Schemes.AbelianScheme.Isogeny A D.abelian)
    (δ : Fin g → ℕ) (hδ : p.HasPolarizationType δ)
    (qS : S ⟶ Spec (.of ℚ)) (d : ℕ) (hd : 0 < d)
    (m : A.scheme ⟶ D.abelian.scheme) (L : Line.Bundles.LineBundle A.scheme.left)
    (hL : L.IsAmple)
    (e : (((D.poincareAt m).tensor (L.pullback (fst A.scheme A.scheme).left)).tensor
      (L.pullback (snd A.scheme A.scheme).left)).sheaf ≅ (L.pullback μ[A.scheme].left).sheaf)
    (hp : A.multiplication (2 * d) ≫ p.hom = m)
    (eG : (A.zeroNormalizedBundle L).sheaf ≅
      ((PoincareGraph.Bundles.poincareGraphBundle D p.hom).tensorPower d).sheaf) : PolarizationData.Polarization D δ where
  isogeny := p
  kernelType := hδ
  positive K _ _ s := by
    let : IsAffineHom s := Quotients.FiniteDescent.LineTrivializationOf.Construction.LineTrivialization.isAffineHom_from_field s
    let : IsAffineHom (pullback.fst A.scheme.hom s) :=
      MorphismProperty.of_isPullback (P := @IsAffineHom)
        (IsPullback.of_hasPullback A.scheme.hom s).flip (inferInstance : IsAffineHom s)
    exact Rational.DivisorPolarization.positiveOnGeometricFiber_of_rational_divisor_graphPower
      D p.hom qS d hd m L e hp eG K s
        (hL.pullback_of_isAffineHom (pullback.fst A.scheme.hom s))

/-- 对仿射基底上的丰沛族，在沿任意测试概形作基变换后，
整除所得的同态与图像比较在该测试概形上给出一个极化。 -/
def PolarizationData.Polarization.ofBaseChangedRationalDivisorGraphPower
    {S T : Scheme} [IsAffine S] {g : ℕ} {A : Abelian.Schemes.AbelianScheme g S}
    (D : Dual.Data.DualAbelianData A) (b : T ⟶ S)
    (p : Abelian.Schemes.AbelianScheme.Isogeny (A.pullback b) (D.abelian.pullback b))
    (δ : Fin g → ℕ) (hδ : p.HasPolarizationType δ)
    (qS : S ⟶ Spec (.of ℚ)) (d : ℕ) (hd : 0 < d)
    (m : A.scheme ⟶ D.abelian.scheme) (L : Line.Bundles.LineBundle A.scheme.left)
    (hL : L.IsAmple)
    (e : (((D.poincareAt m).tensor (L.pullback (fst A.scheme A.scheme).left)).tensor
      (L.pullback (snd A.scheme A.scheme).left)).sheaf ≅ (L.pullback μ[A.scheme].left).sheaf)
    (hp : (A.pullback b).multiplication (2 * d) ≫ p.hom = (Over.pullback b).map m)
    (eG : ((A.zeroNormalizedBundle L).pullback (pullback.fst A.scheme.hom b)).sheaf ≅
      ((PoincareGraph.Bundles.poincareGraphBundle (D.pullback b) p.hom).tensorPower d).sheaf) :
    PolarizationData.Polarization (D.pullback b) δ :=
  PolarizationData.Polarization.ofRationalDivisorGraphPower (D.pullback b) p δ hδ (b ≫ qS) d hd
    ((Over.pullback b).map m) (L.pullback (pullback.fst A.scheme.hom b))
    (hL.relativelyAmple_after_baseChange (IsPullback.of_hasPullback A.scheme.hom b))
    (Rational.DivisorPolarization.inducingFormulaBaseChangeIso D m L e b) hp
    ((A.zeroNormalizedBundle_baseChangeIso L b).symm ≪≫ eG)

/-- 由在零点处归一化的线丛的诱导公式得到正性。
只要求原线丛在该纤维上丰沛。 -/
theorem Rational.DivisorPolarization.positiveOnGeometricFiber_of_normalized_rational_divisor_graphPower
    {S : Scheme} {g : ℕ} {A : Abelian.Schemes.AbelianScheme g S}
    (D : Dual.Data.DualAbelianData A) (p : A.scheme ⟶ D.abelian.scheme) [IsMonHom p]
    (qS : S ⟶ Spec (.of ℚ)) (d : ℕ) (hd : 0 < d)
    (m : A.scheme ⟶ D.abelian.scheme) (L : Line.Bundles.LineBundle A.scheme.left)
    (e : (((D.poincareAt m).tensor
      ((A.zeroNormalizedBundle L).pullback (fst A.scheme A.scheme).left)).tensor
      ((A.zeroNormalizedBundle L).pullback (snd A.scheme A.scheme).left)).sheaf ≅
        ((A.zeroNormalizedBundle L).pullback μ[A.scheme].left).sheaf)
    (hp : A.multiplication (2 * d) ≫ p = m)
    (eG : (A.zeroNormalizedBundle L).sheaf ≅
      ((PoincareGraph.Bundles.poincareGraphBundle D p).tensorPower d).sheaf)
    (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S)
    (hL : (L.pullback (pullback.fst A.scheme.hom s)).IsAmple) :
    PolarizationData.PositiveOnGeometricFiber D p K s := by
  let a : (A.zeroNormalizedBundle (A.zeroNormalizedBundle L)).sheaf ≅
      (A.zeroNormalizedBundle L).sheaf :=
    Line.Bundles.LineBundle.sectionNormalized_fixedIso A.scheme.hom η[A.scheme].left
      (A.zeroNormalizedBundle L) ⟨A.zeroNormalizedBundle_zeroIso L⟩
  have hN : ((A.zeroNormalizedBundle L).pullback (pullback.fst A.scheme.hom s)).IsAmple :=
    (Rational.DivisorPolarization.zeroNormalizedBundle_isAmple_overField (A.pullback s)
      (L.pullback (pullback.fst A.scheme.hom s)) hL).of_iso
        (A.zeroNormalizedBundle_baseChangeIso L s).symm
  exact Rational.DivisorPolarization.positiveOnGeometricFiber_of_rational_divisor_graphPower
    D p qS d hd m (A.zeroNormalizedBundle L) e hp (a ≪≫ eG) K s hN

/-- 相对丰沛的原线丛连同其实际的归一化诱导
公式给出原极化。 -/
def PolarizationData.Polarization.ofNormalizedRationalDivisorGraphPower
    {S : Scheme} {g : ℕ} {A : Abelian.Schemes.AbelianScheme g S}
    (D : Dual.Data.DualAbelianData A) (p : Abelian.Schemes.AbelianScheme.Isogeny A D.abelian)
    (δ : Fin g → ℕ) (hδ : p.HasPolarizationType δ)
    (qS : S ⟶ Spec (.of ℚ)) (d : ℕ) (hd : 0 < d)
    (m : A.scheme ⟶ D.abelian.scheme) (L : Line.Bundles.LineBundle A.scheme.left)
    (hL : L.IsRelativelyAmple A.scheme.hom)
    (e : (((D.poincareAt m).tensor
      ((A.zeroNormalizedBundle L).pullback (fst A.scheme A.scheme).left)).tensor
      ((A.zeroNormalizedBundle L).pullback (snd A.scheme A.scheme).left)).sheaf ≅
        ((A.zeroNormalizedBundle L).pullback μ[A.scheme].left).sheaf)
    (hp : A.multiplication (2 * d) ≫ p.hom = m)
    (eG : (A.zeroNormalizedBundle L).sheaf ≅
      ((PoincareGraph.Bundles.poincareGraphBundle D p.hom).tensorPower d).sheaf) : PolarizationData.Polarization D δ where
  isogeny := p
  kernelType := hδ
  positive K _ _ s := Rational.DivisorPolarization.positiveOnGeometricFiber_of_normalized_rational_divisor_graphPower
    D p.hom qS d hd m L e hp eG K s
      (hL.isAmple_after_affine_cartesian (IsPullback.of_hasPullback A.scheme.hom s))

/-- 在有理数域上的任意基底上，对归一化诱导公式而言，原线丛
绝对丰沛便已足够。 -/
def PolarizationData.Polarization.ofAmpleNormalizedRationalDivisorGraphPower
    {S : Scheme} {g : ℕ} {A : Abelian.Schemes.AbelianScheme g S}
    (D : Dual.Data.DualAbelianData A) (p : Abelian.Schemes.AbelianScheme.Isogeny A D.abelian)
    (δ : Fin g → ℕ) (hδ : p.HasPolarizationType δ)
    (qS : S ⟶ Spec (.of ℚ)) (d : ℕ) (hd : 0 < d)
    (m : A.scheme ⟶ D.abelian.scheme) (L : Line.Bundles.LineBundle A.scheme.left)
    (hL : L.IsAmple)
    (e : (((D.poincareAt m).tensor
      ((A.zeroNormalizedBundle L).pullback (fst A.scheme A.scheme).left)).tensor
      ((A.zeroNormalizedBundle L).pullback (snd A.scheme A.scheme).left)).sheaf ≅
        ((A.zeroNormalizedBundle L).pullback μ[A.scheme].left).sheaf)
    (hp : A.multiplication (2 * d) ≫ p.hom = m)
    (eG : (A.zeroNormalizedBundle L).sheaf ≅
      ((PoincareGraph.Bundles.poincareGraphBundle D p.hom).tensorPower d).sheaf) : PolarizationData.Polarization D δ where
  isogeny := p
  kernelType := hδ
  positive K _ _ s := by
    let : IsAffineHom s := Quotients.FiniteDescent.LineTrivializationOf.Construction.LineTrivialization.isAffineHom_from_field s
    let : IsAffineHom (pullback.fst A.scheme.hom s) :=
      MorphismProperty.of_isPullback (P := @IsAffineHom)
        (IsPullback.of_hasPullback A.scheme.hom s).flip (inferInstance : IsAffineHom s)
    exact Rational.DivisorPolarization.positiveOnGeometricFiber_of_normalized_rational_divisor_graphPower
      D p.hom qS d hd m L e hp eG K s
        (hL.pullback_of_isAffineHom (pullback.fst A.scheme.hom s))

/-- 在任意测试概形上，只需有原始的归一化图像线丛幂比较
即可，无须假定归一化线丛在该测试概形上丰沛。 -/
def PolarizationData.Polarization.ofBaseChangedNormalizedRationalDivisorGraphPower
    {S T : Scheme} [IsAffine S] {g : ℕ} {A : Abelian.Schemes.AbelianScheme g S}
    (D : Dual.Data.DualAbelianData A) (b : T ⟶ S)
    (p : Abelian.Schemes.AbelianScheme.Isogeny (A.pullback b) (D.abelian.pullback b))
    (δ : Fin g → ℕ) (hδ : p.HasPolarizationType δ)
    (qS : S ⟶ Spec (.of ℚ)) (d : ℕ) (hd : 0 < d)
    (m : A.scheme ⟶ D.abelian.scheme) (L : Line.Bundles.LineBundle A.scheme.left)
    (hL : L.IsAmple)
    (e : (((D.poincareAt m).tensor
      ((A.zeroNormalizedBundle L).pullback (fst A.scheme A.scheme).left)).tensor
      ((A.zeroNormalizedBundle L).pullback (snd A.scheme A.scheme).left)).sheaf ≅
        ((A.zeroNormalizedBundle L).pullback μ[A.scheme].left).sheaf)
    (hp : (A.pullback b).multiplication (2 * d) ≫ p.hom = (Over.pullback b).map m)
    (eG : ((A.zeroNormalizedBundle L).pullback (pullback.fst A.scheme.hom b)).sheaf ≅
      ((PoincareGraph.Bundles.poincareGraphBundle (D.pullback b) p.hom).tensorPower d).sheaf) :
    PolarizationData.Polarization (D.pullback b) δ :=
  PolarizationData.Polarization.ofNormalizedRationalDivisorGraphPower (D.pullback b) p δ hδ (b ≫ qS) d hd
    ((Over.pullback b).map m) (L.pullback (pullback.fst A.scheme.hom b))
    (hL.relativelyAmple_after_baseChange (IsPullback.of_hasPullback A.scheme.hom b))
    (Rational.DivisorPolarization.inducingFormulaLineIso (D.pullback b) ((Over.pullback b).map m)
      (A.zeroNormalizedBundle_baseChangeIso L b)
      (Rational.DivisorPolarization.inducingFormulaBaseChangeIso D m (A.zeroNormalizedBundle L) e b)) hp
    ((A.zeroNormalizedBundle_baseChangeIso L b).symm ≪≫ eG)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
