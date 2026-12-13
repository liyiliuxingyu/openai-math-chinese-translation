/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.AffineSpace
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Localization
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.StandardEtale
import Mathlib.Analysis.Calculus.ContDiff.RCLike -- shake: keep
import Mathlib.Analysis.Calculus.Deriv.Polynomial -- shake: keep
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

import HodgeConjecture.Mathlib.CategoryTheory.ConcreteCategory.Notation
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.RingTheory.Unramified.LocalStructure

namespace OAI.AlgebraicGeometry.ComplexPoint.Etale

open _root_.AlgebraicGeometry

/-!
# 平展态射的复点

多项式环上标准平展代数的复点构成单个多项式的零点集，
且该多项式对指定变量的偏导数在这些点处非零。通过复隐函数定理
可显式给出局部坐标图，使得投影到多项式环各坐标的映射
为同胚。本文件构造这些坐标图，并将结果传递到相应的
仿射概形上。

坐标图本身是关于 `ℂ`-代数同态的命题，位于命名空间
`AlgebraicGeometry.ComplexAlgHom` 中。只有最后一节将它们传递到概形上，位于命名空间
`AlgebraicGeometry.ComplexPoint` 中。
-/

section

open scoped _root_.Polynomial _root_.Topology ContDiff

open _root_.CategoryTheory _root_.Topology Filter

section
namespace ComplexAlgHom

open ComplexPoint _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point

noncomputable section

variable {n : ℕ} (P : StandardEtalePair (_root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.complexPolynomialRing n))

/-- 在通常的复坐标下对定义标准平展代数的方程
求值。 -/
def standardEtaleEquation (vx : (Fin n → ℂ) × ℂ) : ℂ :=
  Polynomial.eval₂ (MvPolynomial.aeval (R := ℂ) vx.1).toRingHom vx.2 P.f

/-- 若一个多项式的系数是多元复多项式，则其求值映射关于
系数中的各变量和指定的多项式变量联合解析。 -/
lemma analyticAt_polynomialEvaluation
    (p : (_root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.complexPolynomialRing n)[X]) (u : (Fin n → ℂ) × ℂ) :
    AnalyticAt ℂ
      (fun vx ↦ Polynomial.eval₂ (MvPolynomial.aeval (R := ℂ) vx.1).toRingHom vx.2 p) u := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      rw [show (fun vx : (Fin n → ℂ) × ℂ ↦
          Polynomial.eval₂ (MvPolynomial.aeval (R := ℂ) vx.1).toRingHom vx.2 (p + q)) =
          (fun vx ↦
            Polynomial.eval₂ (MvPolynomial.aeval (R := ℂ) vx.1).toRingHom vx.2 p +
            Polynomial.eval₂ (MvPolynomial.aeval (R := ℂ) vx.1).toRingHom vx.2 q) by
        funext vx
        simp]
      exact hp.add hq
  | monomial k a =>
      rw [show (fun vx : (Fin n → ℂ) × ℂ ↦
          Polynomial.eval₂ (MvPolynomial.aeval (R := ℂ) vx.1).toRingHom vx.2
            (Polynomial.monomial k a)) =
          (fun vx ↦ MvPolynomial.eval vx.1 a * vx.2 ^ k) by
        funext vx
        simp]
      have ha : AnalyticAt ℂ (fun z : Fin n → ℂ ↦ MvPolynomial.eval z a) u.1 :=
        AnalyticOnNhd.eval_mvPolynomial a u.1 (Set.mem_univ _)
      exact (ha.comp (ContinuousLinearMap.analyticAt
        (ContinuousLinearMap.fst ℂ (Fin n → ℂ) ℂ) u)).mul
        ((ContinuousLinearMap.analyticAt
          (ContinuousLinearMap.snd ℂ (Fin n → ℂ) ℂ) u).pow k)

lemma analyticAt_standardEtaleEquation (u : (Fin n → ℂ) × ℂ) :
    AnalyticAt ℂ (standardEtaleEquation P) u :=
  analyticAt_polynomialEvaluation P.f u

lemma contDiffAt_standardEtaleEquation (u : (Fin n → ℂ) × ℂ) :
    ContDiffAt ℂ ∞ (standardEtaleEquation P) u :=
  (analyticAt_standardEtaleEquation P u).contDiffAt

/-- 将多项式环的坐标特化后得到的定义多项式。 -/
def standardEtaleFiberPolynomial (z : Fin n → ℂ) : ℂ[X] :=
  P.f.map (MvPolynomial.eval z)

lemma standardEtaleEquation_eq_eval (u : (Fin n → ℂ) × ℂ) :
    standardEtaleEquation P u = (standardEtaleFiberPolynomial P u.1).eval u.2 := by
  simp [standardEtaleEquation, standardEtaleFiberPolynomial, Polynomial.eval_map]

/-- 对指定变量的偏导数在标准平展代数的每个复点处
均非零。 -/
lemma standardEtale_fiberDerivative_ne_zero (z : _root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.standardEtaleCoordinateSpace P) :
    Polynomial.eval₂ (MvPolynomial.aeval (R := ℂ) z.1.1).toRingHom z.1.2
      P.f.derivative ≠ 0 := by
  let : Algebra (_root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.complexPolynomialRing n) ℂ :=
    (MvPolynomial.aeval (R := ℂ) z.1.1).toRingHom.toAlgebra
  have hz : P.HasMap z.1.2 := by
    rw [StandardEtalePair.HasMap]
    constructor
    · simpa [Polynomial.aeval_def, RingHom.algebraMap_toAlgebra] using z.2.1
    · simpa [Polynomial.aeval_def, RingHom.algebraMap_toAlgebra,
        isUnit_iff_ne_zero] using z.2.2
  have hunit := hz.isUnit_derivative_f
  simpa [Polynomial.aeval_def, RingHom.algebraMap_toAlgebra] using hunit.ne_zero

lemma fderiv_standardEtaleEquation_comp_inr (u : (Fin n → ℂ) × ℂ) :
    fderiv ℂ (standardEtaleEquation P) u ∘L
        ContinuousLinearMap.inr ℂ (Fin n → ℂ) ℂ =
      ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
        (Polynomial.eval₂ (MvPolynomial.aeval (R := ℂ) u.1).toRingHom u.2
          P.f.derivative) := by
  have hins : HasFDerivAt (fun t : ℂ ↦ (u.1, t))
      (ContinuousLinearMap.inr ℂ (Fin n → ℂ) ℂ) u.2 :=
    (hasFDerivAt_const u.1 u.2).prodMk (hasFDerivAt_id u.2)
  have hchain :=
    (((contDiffAt_standardEtaleEquation P u).differentiableAt (by simp)).hasFDerivAt).comp u.2 hins
  have hchain' : HasFDerivAt (fun t : ℂ ↦ (standardEtaleFiberPolynomial P u.1).eval t)
      (fderiv ℂ (standardEtaleEquation P) u ∘L
        ContinuousLinearMap.inr ℂ (Fin n → ℂ) ℂ) u.2 := by
    simpa [Function.comp_def, standardEtaleEquation_eq_eval] using hchain
  have hpoly := (standardEtaleFiberPolynomial P u.1).hasFDerivAt u.2
  simpa [standardEtaleFiberPolynomial, Polynomial.derivative_map, Polynomial.eval_map] using
    hchain'.unique hpoly

lemma standardEtale_partial_isInvertible (z : _root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.standardEtaleCoordinateSpace P) :
    (fderiv ℂ (standardEtaleEquation P) z.1 ∘L
      ContinuousLinearMap.inr ℂ (Fin n → ℂ) ℂ).IsInvertible := by
  rw [fderiv_standardEtaleEquation_comp_inr]
  let d := Polynomial.eval₂
    (MvPolynomial.eval z.1.1) z.1.2 P.f.derivative
  have hd : d ≠ 0 := by
    simpa [d] using standardEtale_fiberDerivative_ne_zero P z
  change (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) d).IsInvertible
  apply ContinuousLinearMap.IsInvertible.of_inverse
    (g := ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) d⁻¹)
  · ext
    simp [hd]
  · ext
    simp [hd]

/-- 环境空间中将 `(z, t)` 映为 `(f(z, t), z)` 的隐函数坐标图。 -/
def standardEtaleImplicitOpenPartialHomeomorph (z : _root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.standardEtaleCoordinateSpace P) :
    OpenPartialHomeomorph ((Fin n → ℂ) × ℂ) (ℂ × (Fin n → ℂ)) :=
  let cdf := contDiffAt_standardEtaleEquation P z.1
  let hs := cdf.hasStrictFDerivAt (by simp)
  (hs.implicitFunctionDataOfProdDomain
    (standardEtale_partial_isInvertible P z)).toOpenPartialHomeomorph

@[simp]
lemma standardEtaleImplicitOpenPartialHomeomorph_apply
    (z : _root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.standardEtaleCoordinateSpace P) (u : (Fin n → ℂ) × ℂ) :
    standardEtaleImplicitOpenPartialHomeomorph P z u =
      (standardEtaleEquation P u, u.1) := by
  let cdf := contDiffAt_standardEtaleEquation P z.1
  let hs := cdf.hasStrictFDerivAt (by simp)
  let φ : ImplicitFunctionData ℂ ((Fin n → ℂ) × ℂ) ℂ (Fin n → ℂ) :=
    hs.implicitFunctionDataOfProdDomain (standardEtale_partial_isInvertible P z)
  change φ.toOpenPartialHomeomorph u = _
  simp [φ]

lemma standardEtale_mem_implicit_source (z : _root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.standardEtaleCoordinateSpace P) :
    z.1 ∈ (standardEtaleImplicitOpenPartialHomeomorph P z).source := by
  let cdf := contDiffAt_standardEtaleEquation P z.1
  let hs := cdf.hasStrictFDerivAt (by simp)
  let φ : ImplicitFunctionData ℂ ((Fin n → ℂ) × ℂ) ℂ (Fin n → ℂ) :=
    hs.implicitFunctionDataOfProdDomain (standardEtale_partial_isInvertible P z)
  simpa [standardEtaleImplicitOpenPartialHomeomorph, φ] using
    φ.pt_mem_toOpenPartialHomeomorph_source

/-- 在通常的复坐标下对用于局部化的多项式求值。 -/
def standardEtaleLocalizationEquation (u : (Fin n → ℂ) × ℂ) : ℂ :=
  Polynomial.eval₂ (MvPolynomial.aeval (R := ℂ) u.1).toRingHom u.2 P.g

lemma analyticAt_standardEtaleLocalizationEquation (u : (Fin n → ℂ) × ℂ) :
    AnalyticAt ℂ (standardEtaleLocalizationEquation P) u :=
  analyticAt_polynomialEvaluation P.g u

/-- 在通常的复坐标下，对标准平展代数的两层多项式表示中的
代表元求值。其中外层变量映为
用于局部化的多项式的值的倒数。 -/
def standardEtaleBivariateEvaluation
    (q : (_root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.complexPolynomialRing n)[X][X]) (u : (Fin n → ℂ) × ℂ) : ℂ :=
  Polynomial.eval₂
    (Polynomial.eval₂RingHom (MvPolynomial.aeval (R := ℂ) u.1).toRingHom u.2)
    (standardEtaleLocalizationEquation P u)⁻¹ q

/-- 标准平展表示中每个代表元的求值映射，在用于局部化的多项式
非零的地方均解析。 -/
lemma analyticAt_standardEtaleBivariateEvaluation
    (q : (_root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.complexPolynomialRing n)[X][X]) (u : (Fin n → ℂ) × ℂ)
    (hu : standardEtaleLocalizationEquation P u ≠ 0) :
    AnalyticAt ℂ (standardEtaleBivariateEvaluation P q) u := by
  have hginv : AnalyticAt ℂ (fun v ↦ (standardEtaleLocalizationEquation P v)⁻¹) u :=
    (analyticAt_standardEtaleLocalizationEquation P u).inv hu
  induction q using Polynomial.induction_on' with
  | add q r hq hr =>
      rw [show standardEtaleBivariateEvaluation P (q + r) =
          fun v ↦ standardEtaleBivariateEvaluation P q v +
            standardEtaleBivariateEvaluation P r v by
        funext v
        simp [standardEtaleBivariateEvaluation]]
      exact hq.add hr
  | monomial k a =>
      rw [show standardEtaleBivariateEvaluation P (Polynomial.monomial k a) =
          fun v ↦
            Polynomial.eval₂ (MvPolynomial.aeval (R := ℂ) v.1).toRingHom v.2 a *
              (standardEtaleLocalizationEquation P v)⁻¹ ^ k by
        funext v
        simp [standardEtaleBivariateEvaluation]]
      exact (analyticAt_polynomialEvaluation a u).mul (hginv.pow k)

lemma continuous_standardEtaleLocalizationEquation :
    Continuous (standardEtaleLocalizationEquation P) := by
  have hcoord : Continuous (fun u : (Fin n → ℂ) × ℂ ↦
      ((_root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.mvPolynomialAlgHomHomeomorph n).symm u.1, u.2)) :=
    ((_root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.mvPolynomialAlgHomHomeomorph n).symm.continuous.comp continuous_fst).prodMk continuous_snd
  exact (_root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.continuous_eval₂_varying P.g).comp hcoord

/-- 以 `z` 为中心的标准平展坐标图的定义域。 -/
def standardEtaleChartSource (z : _root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.standardEtaleCoordinateSpace P) :
    Set (_root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.standardEtaleCoordinateSpace P) :=
  Subtype.val ⁻¹' (standardEtaleImplicitOpenPartialHomeomorph P z).source

/-- 以 `z` 为中心的标准平展坐标图的目标区域。第二个条件保留了
定义标准平展代数所用的局部化。 -/
def standardEtaleChartTarget (z : _root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.standardEtaleCoordinateSpace P) : Set (Fin n → ℂ) :=
  {w | (0, w) ∈ (standardEtaleImplicitOpenPartialHomeomorph P z).target ∧
    standardEtaleLocalizationEquation P
      ((standardEtaleImplicitOpenPartialHomeomorph P z).symm (0, w)) ≠ 0}

lemma isOpen_standardEtaleChartSource (z : _root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.standardEtaleCoordinateSpace P) :
    IsOpen (standardEtaleChartSource P z) :=
  (standardEtaleImplicitOpenPartialHomeomorph P z).open_source.preimage continuous_subtype_val

lemma isOpen_standardEtaleChartTarget (z : _root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.standardEtaleCoordinateSpace P) :
    IsOpen (standardEtaleChartTarget P z) := by
  let T := standardEtaleImplicitOpenPartialHomeomorph P z
  let zeroSection : (Fin n → ℂ) → ℂ × (Fin n → ℂ) := fun w ↦ (0, w)
  let targetZero : Set (Fin n → ℂ) := zeroSection ⁻¹' T.target
  have hzero : Continuous zeroSection := continuous_const.prodMk continuous_id
  have htargetZero : IsOpen targetZero := T.open_target.preimage hzero
  have hinv : ContinuousOn (fun w : Fin n → ℂ ↦ T.symm (zeroSection w)) targetZero :=
    T.continuousOn_invFun.comp hzero.continuousOn fun _ hw ↦ hw
  have hloc : ContinuousOn
      (fun w : Fin n → ℂ ↦ standardEtaleLocalizationEquation P (T.symm (zeroSection w)))
      targetZero :=
    continuous_standardEtaleLocalizationEquation P |>.comp_continuousOn hinv
  have hopenNe : IsOpen {x : ℂ | x ≠ 0} :=
    isOpen_ne_fun continuous_id continuous_const
  exact hloc.isOpen_inter_preimage htargetZero hopenNe

open scoped Classical in
/-- 标准平展坐标图在目标区域上的逆映射。在目标区域以外，令其取值为中心点，
这是因为 `OpenPartialHomeomorph` 存储的是全函数。 -/
noncomputable def standardEtaleChartInverse (z : _root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.standardEtaleCoordinateSpace P)
    (w : Fin n → ℂ) : _root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.standardEtaleCoordinateSpace P :=
  if hw : w ∈ standardEtaleChartTarget P z then
    ⟨(standardEtaleImplicitOpenPartialHomeomorph P z).symm (0, w), by
      have heq := congrArg Prod.fst
        ((standardEtaleImplicitOpenPartialHomeomorph P z).right_inv hw.1)
      constructor
      · simpa only [standardEtaleEquation,
          standardEtaleImplicitOpenPartialHomeomorph_apply] using heq
      · simpa only [standardEtaleLocalizationEquation] using hw.2⟩
  else z

@[simp]
lemma standardEtaleChartInverse_of_mem (z : _root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.standardEtaleCoordinateSpace P)
    {w : Fin n → ℂ} (hw : w ∈ standardEtaleChartTarget P z) :
    (standardEtaleChartInverse P z w).1 =
      (standardEtaleImplicitOpenPartialHomeomorph P z).symm (0, w) := by
  simp [standardEtaleChartInverse, hw]

lemma standardEtale_base_mem_chartTarget (z x : _root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.standardEtaleCoordinateSpace P)
    (hx : x ∈ standardEtaleChartSource P z) :
    x.1.1 ∈ standardEtaleChartTarget P z := by
  let T := standardEtaleImplicitOpenPartialHomeomorph P z
  have hmap : T x.1 ∈ T.target := T.map_source hx
  have hTx : T x.1 = (0, x.1.1) := by
    rw [standardEtaleImplicitOpenPartialHomeomorph_apply]
    exact Prod.ext (by simpa [standardEtaleEquation] using x.2.1) rfl
  constructor
  · rwa [← hTx]
  · have hinv : T.symm (0, x.1.1) = x.1 := by
      rw [← hTx]
      exact T.left_inv hx
    change standardEtaleLocalizationEquation P (T.symm (0, x.1.1)) ≠ 0
    rw [hinv]
    simpa only [standardEtaleLocalizationEquation] using x.2.2

lemma standardEtaleChartInverse_base (z : _root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.standardEtaleCoordinateSpace P)
    {w : Fin n → ℂ} (hw : w ∈ standardEtaleChartTarget P z) :
    (standardEtaleChartInverse P z w).1.1 = w := by
  have hright := congrArg Prod.snd
    ((standardEtaleImplicitOpenPartialHomeomorph P z).right_inv hw.1)
  rw [standardEtaleChartInverse_of_mem P z hw]
  simpa only [standardEtaleImplicitOpenPartialHomeomorph_apply] using hright

lemma standardEtaleChartInverse_left (z x : _root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.standardEtaleCoordinateSpace P)
    (hx : x ∈ standardEtaleChartSource P z) :
    standardEtaleChartInverse P z x.1.1 = x := by
  apply Subtype.ext
  rw [standardEtaleChartInverse_of_mem P z (standardEtale_base_mem_chartTarget P z x hx)]
  have hTx : (standardEtaleImplicitOpenPartialHomeomorph P z) x.1 = (0, x.1.1) := by
    rw [standardEtaleImplicitOpenPartialHomeomorph_apply]
    exact Prod.ext (by simpa [standardEtaleEquation] using x.2.1) rfl
  rw [← hTx]
  exact (standardEtaleImplicitOpenPartialHomeomorph P z).left_inv hx

lemma continuousOn_standardEtaleChartInverse (z : _root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.standardEtaleCoordinateSpace P) :
    ContinuousOn (standardEtaleChartInverse P z) (standardEtaleChartTarget P z) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let T := standardEtaleImplicitOpenPartialHomeomorph P z
  have hzero : Continuous (fun w : standardEtaleChartTarget P z ↦ ((0 : ℂ), w.1)) :=
    continuous_const.prodMk continuous_subtype_val
  have hzeroTarget : ∀ w : standardEtaleChartTarget P z, (0, w.1) ∈ T.target :=
    fun w ↦ w.2.1
  have hzeroRestrict : Continuous (fun w : standardEtaleChartTarget P z ↦
      (⟨(0, w.1), hzeroTarget w⟩ : T.target)) :=
    hzero.subtype_mk hzeroTarget
  have hTinv : Continuous (T.target.domRestrict T.symm) :=
    continuousOn_iff_continuous_domRestrict.mp T.continuousOn_invFun
  have hambient : Continuous (fun w : standardEtaleChartTarget P z ↦ T.symm (0, w.1)) :=
    hTinv.comp hzeroRestrict
  have hcoordinate : Continuous (fun w : standardEtaleChartTarget P z ↦
      (⟨T.symm (0, w.1), by
        have heq := congrArg Prod.fst (T.right_inv w.2.1)
        constructor
        · simpa [T, standardEtaleEquation] using heq
        · simpa [standardEtaleLocalizationEquation] using w.2.2⟩ :
        _root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.standardEtaleCoordinateSpace P)) :=
    hambient.subtype_mk _
  convert hcoordinate using 1
  exact funext fun w ↦ Subtype.ext (standardEtaleChartInverse_of_mem P z w.2)

/-- 标准平展投影坐标图在环境空间中的逆映射在其目标区域内
处处解析。隐函数定理给出的同胚在这些点处的导数可逆，因为
标准平展方程的解集上每一点处对指定变量的偏导数都非零。 -/
lemma analyticAt_standardEtaleImplicitOpenPartialHomeomorph_symm_zero
    (z : _root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.standardEtaleCoordinateSpace P) {w : Fin n → ℂ}
    (hw : w ∈ standardEtaleChartTarget P z) :
    AnalyticAt ℂ (standardEtaleImplicitOpenPartialHomeomorph P z).symm (0, w) := by
  let T := standardEtaleImplicitOpenPartialHomeomorph P z
  let q : _root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.standardEtaleCoordinateSpace P := standardEtaleChartInverse P z w
  have hqval : q.1 = T.symm (0, w) := standardEtaleChartInverse_of_mem P z hw
  let cdf := contDiffAt_standardEtaleEquation P q.1
  let hs := cdf.hasStrictFDerivAt (by simp)
  let φ := hs.implicitFunctionDataOfProdDomain (standardEtale_partial_isInvertible P q)
  let e : ((Fin n → ℂ) × ℂ) ≃L[ℂ] (ℂ × (Fin n → ℂ)) :=
    φ.leftDeriv.equivProdOfSurjectiveOfIsCompl φ.rightDeriv φ.range_leftDeriv
      φ.range_rightDeriv φ.isCompl_ker
  have hleft : φ.leftFun = standardEtaleEquation P := by
    simpa only [φ] using
      HasStrictFDerivAt.leftFun_implicitFunctionDataOfProdDomain hs
        (standardEtale_partial_isInvertible P q)
  have hright : φ.rightFun = Prod.fst := by
    simpa only [φ] using
      HasStrictFDerivAt.rightFun_implicitFunctionDataOfProdDomain hs
        (standardEtale_partial_isInvertible P q)
  have hfun : (T : ((Fin n → ℂ) × ℂ) → (ℂ × (Fin n → ℂ))) = φ.prodFun := by
    funext u
    rw [ImplicitFunctionData.prodFun_apply]
    rw [hleft, hright]
    exact standardEtaleImplicitOpenPartialHomeomorph_apply P z u
  have hderiv : fderiv ℂ (T : ((Fin n → ℂ) × ℂ) → (ℂ × (Fin n → ℂ)))
      (T.symm (0, w)) = (e : ((Fin n → ℂ) × ℂ) →L[ℂ] (ℂ × (Fin n → ℂ))) := by
    rw [hfun, ← hqval]
    simpa only [e, φ, HasStrictFDerivAt.pt_implicitFunctionDataOfProdDomain] using
      φ.hasStrictFDerivAt.hasFDerivAt.fderiv
  apply T.analyticAt_symm hw.1
  · rw [← hqval]
    have hTformula :
        (T : ((Fin n → ℂ) × ℂ) → (ℂ × (Fin n → ℂ))) =
          fun u ↦ (standardEtaleEquation P u, u.1) := by
      funext u
      exact standardEtaleImplicitOpenPartialHomeomorph_apply P z u
    rw [hTformula]
    exact (analyticAt_standardEtaleEquation P q.1).prod
      (ContinuousLinearMap.analyticAt (ContinuousLinearMap.fst ℂ (Fin n → ℂ) ℂ) q.1)
  · exact hderiv

/-- 在环境坐标下，标准平展投影坐标图的逆分支在整个目标区域上
复解析。 -/
lemma analyticAt_standardEtaleChartInverse_val
    (z : _root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.standardEtaleCoordinateSpace P) {w : Fin n → ℂ}
    (hw : w ∈ standardEtaleChartTarget P z) :
    AnalyticAt ℂ (fun v ↦ (standardEtaleChartInverse P z v).1) w := by
  let T := standardEtaleImplicitOpenPartialHomeomorph P z
  have hT : AnalyticAt ℂ T.symm (0, w) :=
    analyticAt_standardEtaleImplicitOpenPartialHomeomorph_symm_zero P z hw
  have hzero : AnalyticAt ℂ (fun v : Fin n → ℂ ↦ ((0 : ℂ), v)) w := by fun_prop
  apply (hT.comp hzero).congr
  filter_upwards [(isOpen_standardEtaleChartTarget P z).eventually_mem hw] with v hv
  exact (standardEtaleChartInverse_of_mem P z hv).symm

/-- 在通常坐标下对商环元素的代表元求值，所得结果与显式的
二元多项式公式一致。 -/
lemma standardEtaleCoordinateHomeomorph_symm_mk
    (z : _root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.standardEtaleCoordinateSpace P) (q : (_root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.complexPolynomialRing n)[X][X]) :
    (_root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.standardEtaleCoordinateHomeomorph P).symm z (Ideal.Quotient.mk _ q) =
      standardEtaleBivariateEvaluation P q z.1 := by
  change _root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.standardEtalePointToAlgHom P
      ((_root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.standardEtalePointCoordinateHomeomorph P).symm z) (Ideal.Quotient.mk _ q) = _
  rw [_root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.standardEtalePointToAlgHom_mk]
  congr 1

/-- 标准平展代数上的每个正则函数在各投影坐标图中都解析。 -/
lemma analyticAt_standardEtaleCoordinateEvaluation_chart
    (z : _root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.standardEtaleCoordinateSpace P) {w : Fin n → ℂ}
    (hw : w ∈ standardEtaleChartTarget P z) (r : P.Ring) :
    AnalyticAt ℂ
      (fun v ↦ (_root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.standardEtaleCoordinateHomeomorph P).symm
        (standardEtaleChartInverse P z v) r) w := by
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective r
  rw [show (fun v ↦ (_root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.standardEtaleCoordinateHomeomorph P).symm
      (standardEtaleChartInverse P z v) (Ideal.Quotient.mk _ q)) =
      fun v ↦ standardEtaleBivariateEvaluation P q
        (standardEtaleChartInverse P z v).1 by
    funext v
    exact standardEtaleCoordinateHomeomorph_symm_mk P _ q]
  have hloc : standardEtaleLocalizationEquation P
      (standardEtaleChartInverse P z w).1 ≠ 0 := by
    simpa only [standardEtaleLocalizationEquation] using
      (standardEtaleChartInverse P z w).2.2
  have houter : AnalyticAt ℂ (standardEtaleBivariateEvaluation P q)
      (standardEtaleChartInverse P z w).1 :=
    analyticAt_standardEtaleBivariateEvaluation P q _ hloc
  have hinner : AnalyticAt ℂ
      (fun v ↦ (standardEtaleChartInverse P z v).1) w :=
    analyticAt_standardEtaleChartInverse_val P z hw
  exact houter.comp_of_eq hinner rfl

/-- 标准平展点的一个邻域。在该邻域上，向多项式环坐标的投影
是到一个开集的同胚。 -/
noncomputable def standardEtaleProjectionChart (z : _root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.standardEtaleCoordinateSpace P) :
    OpenPartialHomeomorph (_root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.standardEtaleCoordinateSpace P) (Fin n → ℂ) where
  toFun x := x.1.1
  invFun := standardEtaleChartInverse P z
  source := standardEtaleChartSource P z
  target := standardEtaleChartTarget P z
  map_source' x hx := standardEtale_base_mem_chartTarget P z x hx
  map_target' w hw := by
    change (standardEtaleChartInverse P z w).1 ∈
      (standardEtaleImplicitOpenPartialHomeomorph P z).source
    rw [standardEtaleChartInverse_of_mem P z hw]
    exact (standardEtaleImplicitOpenPartialHomeomorph P z).map_target hw.1
  left_inv' x hx := standardEtaleChartInverse_left P z x hx
  right_inv' w hw := standardEtaleChartInverse_base P z hw
  continuousOn_toFun := (continuous_fst.comp continuous_subtype_val).continuousOn
  continuousOn_invFun := continuousOn_standardEtaleChartInverse P z
  open_source := _root_.OAI.AlgebraicGeometry.ComplexPoint.Etale.ComplexAlgHom.isOpen_standardEtaleChartSource P z
  open_target := _root_.OAI.AlgebraicGeometry.ComplexPoint.Etale.ComplexAlgHom.isOpen_standardEtaleChartTarget P z

@[simp]
lemma standardEtaleProjectionChart_symm_apply
    (z : _root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.standardEtaleCoordinateSpace P) (w : Fin n → ℂ) :
    (standardEtaleProjectionChart P z).symm w = standardEtaleChartInverse P z w :=
  rfl

/-- 标准平展代数的复代数同态空间上的一个投影坐标图。 -/
noncomputable def standardEtaleAlgHomProjectionChart (u : P.Ring →ₐ[ℂ] ℂ) :
    OpenPartialHomeomorph (P.Ring →ₐ[ℂ] ℂ) (Fin n → ℂ) :=
  (_root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.standardEtaleCoordinateHomeomorph P).toOpenPartialHomeomorph.trans
    (standardEtaleProjectionChart P (_root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.standardEtaleCoordinateHomeomorph P u))

lemma mem_standardEtaleAlgHomProjectionChart_source (u : P.Ring →ₐ[ℂ] ℂ) :
    u ∈ (standardEtaleAlgHomProjectionChart P u).source := by
  constructor
  · simp
  · change _root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.standardEtaleCoordinateHomeomorph P u ∈
      (standardEtaleProjectionChart P (_root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.standardEtaleCoordinateHomeomorph P u)).source
    exact standardEtale_mem_implicit_source P (_root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.standardEtaleCoordinateHomeomorph P u)

/-- 每个正则函数与标准平展代数的同态空间上的投影坐标图的
逆映射复合后都解析。 -/
lemma analyticAt_standardEtaleAlgHomProjectionChart_symm_apply
    (u : P.Ring →ₐ[ℂ] ℂ) {w : Fin n → ℂ}
    (hw : w ∈ (standardEtaleAlgHomProjectionChart P u).target) (r : P.Ring) :
    AnalyticAt ℂ
      (fun v ↦ (standardEtaleAlgHomProjectionChart P u).symm v r) w := by
  have hw' : w ∈ standardEtaleChartTarget P (_root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.standardEtaleCoordinateHomeomorph P u) := by
    rw [standardEtaleAlgHomProjectionChart, OpenPartialHomeomorph.trans_target] at hw
    exact hw.1
  simpa only [standardEtaleAlgHomProjectionChart, OpenPartialHomeomorph.coe_trans_symm,
    Function.comp_apply, Homeomorph.toOpenPartialHomeomorph_symm_apply,
    standardEtaleProjectionChart_symm_apply] using
    analyticAt_standardEtaleCoordinateEvaluation_chart P
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.standardEtaleCoordinateHomeomorph P u) hw' r

variable (S : Type) [CommRing S] [Algebra ℂ S]
  [Algebra (_root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.complexPolynomialRing n) S]
  [IsScalarTower ℂ (_root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.complexPolynomialRing n) S]
  [Algebra.IsStandardEtale (_root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.complexPolynomialRing n) S]

/-- 为标准平展代数选定的一个标准平展表示。 -/
def chosenStandardEtalePresentation :
    StandardEtalePresentation (_root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.complexPolynomialRing n) S :=
  Algebra.IsStandardEtale.nonempty_standardEtalePresentation.some

/-- 所选的表示也是一个复代数同构。 -/
def standardEtalePresentationComplexAlgEquiv :
    S ≃ₐ[ℂ] (chosenStandardEtalePresentation (n := n) S).P.Ring :=
  (chosenStandardEtalePresentation (n := n) S).equivRing.restrictScalars ℂ

/-- 将标准平展代数的复点限制到底部的多项式环。 -/
def isStandardEtaleBaseAlgHom (u : S →ₐ[ℂ] ℂ) :
    _root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.complexPolynomialRing n →ₐ[ℂ] ℂ :=
  u.comp (IsScalarTower.toAlgHom ℂ (_root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.complexPolynomialRing n) S)

/-- 通过选定的标准平展表示传递得到的任意标准平展代数上的
投影坐标图。 -/
noncomputable def isStandardEtaleAlgHomProjectionChart (u : S →ₐ[ℂ] ℂ) :
    OpenPartialHomeomorph (S →ₐ[ℂ] ℂ) (Fin n → ℂ) :=
  let e := standardEtalePresentationComplexAlgEquiv (n := n) S
  let Q := (chosenStandardEtalePresentation (n := n) S).P
  let q := (_root_.OAI.AlgebraicGeometry.ComplexPoint.Localization.ComplexAlgHom.precompAlgEquivHomeomorph e).symm u
  (_root_.OAI.AlgebraicGeometry.ComplexPoint.Localization.ComplexAlgHom.precompAlgEquivHomeomorph e).symm.toOpenPartialHomeomorph.trans
    (standardEtaleAlgHomProjectionChart Q q)

lemma mem_isStandardEtaleAlgHomProjectionChart_source (u : S →ₐ[ℂ] ℂ) :
    u ∈ (isStandardEtaleAlgHomProjectionChart (n := n) S u).source := by
  let e := standardEtalePresentationComplexAlgEquiv (n := n) S
  let Q := (chosenStandardEtalePresentation (n := n) S).P
  let q := (_root_.OAI.AlgebraicGeometry.ComplexPoint.Localization.ComplexAlgHom.precompAlgEquivHomeomorph e).symm u
  constructor
  · simp
  · change q ∈ (standardEtaleAlgHomProjectionChart Q q).source
    exact mem_standardEtaleAlgHomProjectionChart_source Q q

lemma isStandardEtaleAlgHomProjectionChart_apply (u v : S →ₐ[ℂ] ℂ) :
    isStandardEtaleAlgHomProjectionChart (n := n) S u v =
      _root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.mvPolynomialAlgHomHomeomorph n (isStandardEtaleBaseAlgHom (n := n) S v) := by
  let e := standardEtalePresentationComplexAlgEquiv (n := n) S
  let Q := (chosenStandardEtalePresentation (n := n) S).P
  apply congrArg (_root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.mvPolynomialAlgHomHomeomorph n)
  apply AlgHom.ext
  intro b
  change v (e.symm (algebraMap (_root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.complexPolynomialRing n) Q.Ring b)) =
    v (algebraMap (_root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.complexPolynomialRing n) S b)
  have hb := (chosenStandardEtalePresentation (n := n) S).equivRing.commutes b
  change e (algebraMap (_root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.complexPolynomialRing n) S b) =
    algebraMap (_root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.complexPolynomialRing n) Q.Ring b at hb
  rw [← hb, e.symm_apply_apply]

/-- 正则函数与传递所得的标准平展投影坐标图的逆映射
复合后解析。 -/
lemma analyticAt_isStandardEtaleAlgHomProjectionChart_symm_apply
    (u : S →ₐ[ℂ] ℂ) {w : Fin n → ℂ}
    (hw : w ∈ (isStandardEtaleAlgHomProjectionChart (n := n) S u).target) (r : S) :
    AnalyticAt ℂ
      (fun v ↦ (isStandardEtaleAlgHomProjectionChart (n := n) S u).symm v r) w := by
  let e := standardEtalePresentationComplexAlgEquiv (n := n) S
  let Q := (chosenStandardEtalePresentation (n := n) S).P
  let q := (_root_.OAI.AlgebraicGeometry.ComplexPoint.Localization.ComplexAlgHom.precompAlgEquivHomeomorph e).symm u
  have hw' : w ∈ (standardEtaleAlgHomProjectionChart Q q).target := by
    rw [isStandardEtaleAlgHomProjectionChart, OpenPartialHomeomorph.trans_target] at hw
    exact hw.1
  exact (analyticAt_standardEtaleAlgHomProjectionChart_symm_apply Q q hw' (e r)).congr
    (.of_forall fun _ ↦ rfl)

variable {S}

variable (T : Type) [CommRing T] [Algebra ℂ T]
  [Algebra (_root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.complexPolynomialRing n) T]
  [IsScalarTower ℂ (_root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.complexPolynomialRing n) T]

/-- 将多项式环上的代数的复点限制到底部的
多项式环。 -/
def etaleBaseAlgHom (u : T →ₐ[ℂ] ℂ) : _root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.complexPolynomialRing n →ₐ[ℂ] ℂ :=
  u.comp (IsScalarTower.toAlgHom ℂ (_root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.complexPolynomialRing n) T)

variable [Algebra.Etale (_root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.complexPolynomialRing n) T]

/-- 平展代数在一个复点处的标准平展局部化数据。 -/
structure EtaleStandardNeighborhood (u : T →ₐ[ℂ] ℂ) where
  /-- 在选定点处非零的元素。 -/
  element : T
  /-- 所选元素在该点处非零。 -/
  nonzero : u element ≠ 0
  /-- 关于所选元素作局部化，得到标准平展代数。 -/
  isStandard : Algebra.IsStandardEtale (_root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.complexPolynomialRing n) (Localization.Away element)

omit [IsScalarTower ℂ (_root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.complexPolynomialRing n) T] in
/-- 由平展性可在每个复点处得到标准平展局部化。 -/
lemma nonempty_etaleStandardNeighborhood (u : T →ₐ[ℂ] ℂ) :
    Nonempty (EtaleStandardNeighborhood (n := n) T u) := by
  let Q : Ideal T := RingHom.ker u.toRingHom
  let : Q.IsPrime := RingHom.ker_isPrime u.toRingHom
  obtain ⟨f, hfQ, hfstd⟩ :=
    Algebra.IsEtaleAt.exists_isStandardEtale (R := _root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.complexPolynomialRing n) Q
  refine ⟨⟨f, ?_, hfstd⟩⟩
  simpa [Q, RingHom.mem_ker] using hfQ

/-- 在平展代数的一个复点处选定的标准平展局部化。 -/
noncomputable def etaleStandardNeighborhood (u : T →ₐ[ℂ] ℂ) :
    EtaleStandardNeighborhood (n := n) T u :=
  Classical.choice (nonempty_etaleStandardNeighborhood (n := n) T u)

/-- 所选标准平展局部化中位于 `u` 之上的点。 -/
noncomputable def pointInEtaleStandardNeighborhood (u : T →ₐ[ℂ] ℂ) :
    Localization.Away (etaleStandardNeighborhood (n := n) T u).element →ₐ[ℂ] ℂ :=
  (_root_.OAI.AlgebraicGeometry.ComplexPoint.Localization.ComplexAlgHom.localizationAwayAlgHomHomeomorph T
    (etaleStandardNeighborhood (n := n) T u).element).symm
      ⟨u, (etaleStandardNeighborhood (n := n) T u).nonzero⟩

/-- 任意平展代数的复点空间上的一个投影坐标图。先限制到一个主开邻域，
然后由标准平展坐标图得到该图。 -/
noncomputable def etaleAlgHomProjectionChart (u : T →ₐ[ℂ] ℂ) :
    OpenPartialHomeomorph (T →ₐ[ℂ] ℂ) (Fin n → ℂ) :=
  let D := etaleStandardNeighborhood (n := n) T u
  letI : Algebra.IsStandardEtale (_root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.complexPolynomialRing n) (Localization.Away D.element) :=
    D.isStandard
  (isStandardEtaleAlgHomProjectionChart (n := n) (Localization.Away D.element)
    (pointInEtaleStandardNeighborhood (n := n) T u)).lift_openEmbedding
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Localization.ComplexAlgHom.isOpenEmbedding_localizationAwayAlgHomMap T D.element)

lemma mem_etaleAlgHomProjectionChart_source (u : T →ₐ[ℂ] ℂ) :
    u ∈ (etaleAlgHomProjectionChart (n := n) T u).source := by
  let D := etaleStandardNeighborhood (n := n) T u
  let : Algebra.IsStandardEtale (_root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.complexPolynomialRing n) (Localization.Away D.element) :=
    D.isStandard
  let v := pointInEtaleStandardNeighborhood (n := n) T u
  refine ⟨v, mem_isStandardEtaleAlgHomProjectionChart_source
    (n := n) (Localization.Away D.element) v, ?_⟩
  change (_root_.OAI.AlgebraicGeometry.ComplexPoint.Localization.ComplexAlgHom.localizationAwayAlgHomHomeomorph T D.element v).1 = u
  rw [show v = (_root_.OAI.AlgebraicGeometry.ComplexPoint.Localization.ComplexAlgHom.localizationAwayAlgHomHomeomorph T D.element).symm
    ⟨u, D.nonzero⟩ by rfl, Homeomorph.apply_symm_apply]

lemma etaleAlgHomProjectionChart_apply_of_mem (u v : T →ₐ[ℂ] ℂ)
    (hv : v ∈ (etaleAlgHomProjectionChart (n := n) T u).source) :
    etaleAlgHomProjectionChart (n := n) T u v =
      _root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.mvPolynomialAlgHomHomeomorph n (etaleBaseAlgHom (n := n) T v) := by
  let D := etaleStandardNeighborhood (n := n) T u
  let : Algebra.IsStandardEtale (_root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.complexPolynomialRing n) (Localization.Away D.element) :=
    D.isStandard
  obtain ⟨q, hq, rfl⟩ := hv
  change ((isStandardEtaleAlgHomProjectionChart (n := n) (Localization.Away D.element)
      (pointInEtaleStandardNeighborhood (n := n) T u)).lift_openEmbedding
        (_root_.OAI.AlgebraicGeometry.ComplexPoint.Localization.ComplexAlgHom.isOpenEmbedding_localizationAwayAlgHomMap T D.element))
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Localization.ComplexAlgHom.localizationAwayAlgHomMap T D.element q) = _
  rw [OpenPartialHomeomorph.lift_openEmbedding_apply]
  rw [isStandardEtaleAlgHomProjectionChart_apply]
  apply congrArg (_root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.mvPolynomialAlgHomHomeomorph n)
  apply AlgHom.ext
  intro b
  rfl

/-- 对任意平展代数，每个正则函数与所选投影坐标图的逆映射
复合后都解析。 -/
lemma analyticAt_etaleAlgHomProjectionChart_symm_apply
    (u : T →ₐ[ℂ] ℂ) {w : Fin n → ℂ}
    (hw : w ∈ (etaleAlgHomProjectionChart (n := n) T u).target) (r : T) :
    AnalyticAt ℂ (fun v ↦ (etaleAlgHomProjectionChart (n := n) T u).symm v r) w := by
  let D := etaleStandardNeighborhood (n := n) T u
  let : Algebra.IsStandardEtale (_root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.complexPolynomialRing n) (Localization.Away D.element) :=
    D.isStandard
  let q := pointInEtaleStandardNeighborhood (n := n) T u
  have hw' : w ∈
      (isStandardEtaleAlgHomProjectionChart (n := n) (Localization.Away D.element) q).target := by
    simpa only [etaleAlgHomProjectionChart, OpenPartialHomeomorph.lift_openEmbedding_target] using hw
  have h := analyticAt_isStandardEtaleAlgHomProjectionChart_symm_apply
    (n := n) (Localization.Away D.element) q hw'
      (algebraMap T (Localization.Away D.element) r)
  exact h.congr (.of_forall fun _ ↦ rfl)

end

end ComplexAlgHom
end

section
section

open ComplexAlgHom _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point

noncomputable section

variable {n : ℕ} (P : StandardEtalePair (_root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.complexPolynomialRing n))

/-- 从多项式环的谱到代数仿射空间的复点映射。 -/
def _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.polynomialSpecToAffineSpacePointMap :
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint (Over.mk (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.affineSpecStructureMap (_root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.complexPolynomialRing n))) →
      _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint (Over.mk (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.complexAffineSpace (Fin n) ↘ Spec ↧ℂ)) :=
  _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map (Over.homMk (AffineSpace.SpecIso (Fin n) ↧ℂ).inv (AffineSpace.SpecIso_inv_over ↧ℂ))

/-- 多项式环的谱与仿射空间之间的概形同构在复点上的作用
与对多项式变量求值一致。 -/
lemma _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.affineSpaceEquiv_polynomialSpecToAffineSpacePointMap
    (z : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint (Over.mk (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.affineSpecStructureMap (_root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.complexPolynomialRing n)))) :
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.affineSpaceEquiv (Fin n) (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.polynomialSpecToAffineSpacePointMap (n := n) z) =
      _root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.mvPolynomialAlgHomHomeomorph n (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.affineSpecEquiv (_root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.complexPolynomialRing n) z) := by
  funext i
  change (Scheme.ΓSpecIso ↧ℂ).hom
      (z.left.appTop ((AffineSpace.SpecIso (Fin n) ↧ℂ).inv.appTop
        (AffineSpace.coord (Spec ↧ℂ) i))) =
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.affineSpecEquiv (_root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.complexPolynomialRing n) z (MvPolynomial.X i)
  rw [AffineSpace.SpecIso_inv_appTop_coord]
  rw [_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.affineSpecEquiv_apply, _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.evaluate_top_eq_appTop]

end

end
end

end

end OAI.AlgebraicGeometry.ComplexPoint.Etale
