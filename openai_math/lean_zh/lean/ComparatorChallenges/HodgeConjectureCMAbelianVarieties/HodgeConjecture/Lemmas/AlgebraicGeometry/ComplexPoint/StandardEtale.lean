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
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.AffineScheme
import Mathlib.RingTheory.Etale.StandardEtale

import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Topology.Algebra.MvPolynomial

namespace OAI.AlgebraicGeometry.ComplexPoint.StandardEtale

/-!
# 标准平展代数的复点

多项式环上的标准平展代数的一个复点由一个基点和定义多项式
在该基点处的一个根组成，且局部化所用的多项式在此根处不为零。本文件
将这一对应构造为同胚。为证明逆映射连续，在显式的二元多项式环
商表示中对任意代表元求值。

与 `ComplexPoint.Localization` 一样，这里始终使用 `ℂ`-代数同态，
无须引入概形的复点，故相关内容位于命名空间 `AlgebraicGeometry.ComplexAlgHom` 中。
-/

section

open scoped _root_.Polynomial

open _root_.CategoryTheory _root_.Topology

section
namespace ComplexAlgHom

open ComplexPoint _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point

noncomputable section

/-- 复 `n` 维仿射空间的多项式坐标环。 -/
abbrev complexPolynomialRing (n : ℕ) := MvPolynomial (Fin n) ℂ

/-- 从多项式环出发的复代数同态由其各变量
的像确定。 -/
def mvPolynomialAlgHomEquiv (n : ℕ) :
    (complexPolynomialRing n →ₐ[ℂ] ℂ) ≃ (Fin n → ℂ) where
  toFun φ i := φ (MvPolynomial.X i)
  invFun v := MvPolynomial.aeval v
  left_inv φ := MvPolynomial.algHom_ext fun i ↦ by simp
  right_inv v := funext fun i ↦ by simp

lemma continuous_mvPolynomialAlgHomEquiv (n : ℕ) :
    Continuous (mvPolynomialAlgHomEquiv n) :=
  continuous_pi fun i ↦
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.continuous_affineAlgebraHom_apply (complexPolynomialRing n) (MvPolynomial.X i)

lemma continuous_mvPolynomialAlgHomEquiv_symm (n : ℕ) :
    Continuous (mvPolynomialAlgHomEquiv n).symm := by
  rw [continuous_induced_rng]
  refine continuous_pi fun p ↦ ?_
  simpa [mvPolynomialAlgHomEquiv] using p.continuous_eval

/-- 从多项式环出发的复代数同态所带的逐点收敛拓扑就是各变量取值
组成的元组上的通常欧氏拓扑。 -/
def mvPolynomialAlgHomHomeomorph (n : ℕ) :
    (complexPolynomialRing n →ₐ[ℂ] ℂ) ≃ₜ (Fin n → ℂ) where
  toEquiv := mvPolynomialAlgHomEquiv n
  continuous_toFun := continuous_mvPolynomialAlgHomEquiv n
  continuous_invFun := continuous_mvPolynomialAlgHomEquiv_symm n

variable {n : ℕ} (P : StandardEtalePair (complexPolynomialRing n))

/-- 复多项式环上的标准平展代数所具有的复代数结构。 -/
noncomputable instance standardEtaleRingAlgebra : Algebra ℂ P.Ring :=
  ((algebraMap (complexPolynomialRing n) P.Ring).comp
    (algebraMap ℂ (complexPolynomialRing n))).toAlgebra

noncomputable instance standardEtaleRingIsScalarTower :
    IsScalarTower ℂ (complexPolynomialRing n) P.Ring :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

/-- 满足标准平展对所表示的方程组的一个基点和一个根。 -/
abbrev standardEtalePointSpace :=
  { vx : ((complexPolynomialRing n →ₐ[ℂ] ℂ) × ℂ) //
    Polynomial.eval₂ vx.1 vx.2 P.f = 0 ∧ Polynomial.eval₂ vx.1 vx.2 P.g ≠ 0 }

/-- 由标准平展点的根数据构造复代数同态。 -/
def standardEtalePointToAlgHom (z : standardEtalePointSpace P) : P.Ring →ₐ[ℂ] ℂ :=
  letI : Algebra (complexPolynomialRing n) ℂ := z.1.1.toRingHom.toAlgebra
  letI : IsScalarTower ℂ (complexPolynomialRing n) ℂ :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (z.1.1.commutes c).symm
  have hz : P.HasMap z.1.2 := by
    rw [StandardEtalePair.HasMap]
    constructor
    · simpa [Polynomial.aeval_def, RingHom.algebraMap_toAlgebra] using z.2.1
    · simpa [Polynomial.aeval_def, RingHom.algebraMap_toAlgebra, isUnit_iff_ne_zero] using z.2.2
  (P.lift z.1.2 hz).restrictScalars ℂ

/-- 从标准平展代数的一个复点读出基点及指定的根。 -/
def algHomToStandardEtalePoint (φ : P.Ring →ₐ[ℂ] ℂ) : standardEtalePointSpace P :=
  let v : complexPolynomialRing n →ₐ[ℂ] ℂ :=
    φ.comp (IsScalarTower.toAlgHom ℂ (complexPolynomialRing n) P.Ring)
  let x := φ P.X
  ⟨(v, x), by
    let : Algebra (complexPolynomialRing n) ℂ := v.toRingHom.toAlgebra
    let φB : P.Ring →ₐ[complexPolynomialRing n] ℂ :=
      { toRingHom := φ.toRingHom
        commutes' b := rfl }
    have h := P.hasMap_X.map φB
    constructor
    · simpa [v, x, φB, StandardEtalePair.HasMap, Polynomial.aeval_def,
        RingHom.algebraMap_toAlgebra] using h.1
    · simpa [v, x, φB, StandardEtalePair.HasMap, Polynomial.aeval_def,
        RingHom.algebraMap_toAlgebra, isUnit_iff_ne_zero] using h.2⟩

/-- 从标准平展代数出发的复代数同态与其根数据
一一对应。 -/
def standardEtalePointEquiv :
    (P.Ring →ₐ[ℂ] ℂ) ≃ standardEtalePointSpace P where
  toFun := algHomToStandardEtalePoint P
  invFun := standardEtalePointToAlgHom P
  left_inv φ := by
    let v : complexPolynomialRing n →ₐ[ℂ] ℂ :=
      φ.comp (IsScalarTower.toAlgHom ℂ (complexPolynomialRing n) P.Ring)
    let : Algebra (complexPolynomialRing n) ℂ := v.toRingHom.toAlgebra
    let hscalar : IsScalarTower ℂ (complexPolynomialRing n) ℂ :=
      IsScalarTower.of_algebraMap_eq fun c ↦ (v.commutes c).symm
    let := hscalar
    let φB : P.Ring →ₐ[complexPolynomialRing n] ℂ :=
      { toRingHom := φ.toRingHom
        commutes' b := rfl }
    have heq : P.lift (φ P.X) (P.hasMap_X.map φB) = φB :=
      P.hom_ext (by simp [φB])
    have hres := congrArg
      (fun q : P.Ring →ₐ[complexPolynomialRing n] ℂ ↦ q.restrictScalars ℂ) heq
    have hφ : φB.restrictScalars ℂ = φ := AlgHom.ext fun _ ↦ rfl
    change (P.lift (φ P.X) (P.hasMap_X.map φB)).restrictScalars ℂ = φ
    exact hres.trans hφ
  right_inv z := by
    let : Algebra (complexPolynomialRing n) ℂ := z.1.1.toRingHom.toAlgebra
    let hscalar : IsScalarTower ℂ (complexPolynomialRing n) ℂ :=
      IsScalarTower.of_algebraMap_eq fun c ↦ (z.1.1.commutes c).symm
    let := hscalar
    have hz : P.HasMap z.1.2 := by
      rw [StandardEtalePair.HasMap]
      constructor
      · simpa [Polynomial.aeval_def, RingHom.algebraMap_toAlgebra] using z.2.1
      · simpa [Polynomial.aeval_def, RingHom.algebraMap_toAlgebra, isUnit_iff_ne_zero] using z.2.2
    apply Subtype.ext
    apply Prod.ext
    · refine AlgHom.ext fun b ↦ ?_
      change P.lift z.1.2 hz (algebraMap (complexPolynomialRing n) P.Ring b) = z.1.1 b
      exact (P.lift z.1.2 hz).commutes b
    · change P.lift z.1.2 hz P.X = z.1.2
      exact P.lift_X _ _

lemma continuous_algHomToStandardEtalePoint :
    Continuous (algHomToStandardEtalePoint P) := by
  rw [continuous_induced_rng]
  apply Continuous.prodMk
  · rw [continuous_induced_rng]
    refine continuous_pi fun b ↦ ?_
    simpa [algHomToStandardEtalePoint] using
      _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.continuous_affineAlgebraHom_apply P.Ring
        (algebraMap (complexPolynomialRing n) P.Ring b)
  · simpa [algHomToStandardEtalePoint] using
      _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.continuous_affineAlgebraHom_apply P.Ring P.X

/-- 当系数同态和自变量同时变化时，
多项式求值是连续的。 -/
lemma continuous_eval₂_varying (p : (complexPolynomialRing n)[X]) :
    Continuous (fun vx : (complexPolynomialRing n →ₐ[ℂ] ℂ) × ℂ ↦
      Polynomial.eval₂ vx.1 vx.2 p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      rw [show (fun vx : (complexPolynomialRing n →ₐ[ℂ] ℂ) × ℂ ↦
          Polynomial.eval₂ vx.1 vx.2 (p + q)) =
          (fun vx ↦ Polynomial.eval₂ vx.1 vx.2 p +
            Polynomial.eval₂ vx.1 vx.2 q) by
        funext vx
        simp]
      exact hp.add hq
  | monomial k a =>
      rw [show (fun vx : (complexPolynomialRing n →ₐ[ℂ] ℂ) × ℂ ↦
          Polynomial.eval₂ vx.1 vx.2 (Polynomial.monomial k a)) =
          (fun vx ↦ vx.1 a * vx.2 ^ k) by
        funext vx
        simp]
      exact
        ((_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.continuous_affineAlgebraHom_apply (complexPolynomialRing n) a).comp continuous_fst).mul
          (continuous_snd.pow k)

/-- 用标准平展点映射对商环中的代表元求值。 -/
lemma standardEtalePointToAlgHom_mk (z : standardEtalePointSpace P)
    (q : (complexPolynomialRing n)[X][X]) :
    standardEtalePointToAlgHom P z (Ideal.Quotient.mk _ q) =
      Polynomial.eval₂
        (Polynomial.eval₂RingHom z.1.1 z.1.2)
        (Polynomial.eval₂ z.1.1 z.1.2 P.g)⁻¹ q := by
  let : Algebra (complexPolynomialRing n) ℂ := z.1.1.toRingHom.toAlgebra
  let hscalar : IsScalarTower ℂ (complexPolynomialRing n) ℂ :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (z.1.1.commutes c).symm
  have hz : P.HasMap z.1.2 := by
    rw [StandardEtalePair.HasMap]
    constructor
    · simpa [Polynomial.aeval_def, RingHom.algebraMap_toAlgebra] using z.2.1
    · simpa [Polynomial.aeval_def, RingHom.algebraMap_toAlgebra, isUnit_iff_ne_zero] using z.2.2
  change P.lift z.1.2 hz (Ideal.Quotient.mk _ q) = _
  change Polynomial.aevalAeval z.1.2 (↑hz.2.unit⁻¹ : ℂ) q = _
  have hinv : (↑hz.2.unit⁻¹ : ℂ) =
      (Polynomial.eval₂ z.1.1 z.1.2 P.g)⁻¹ := by
    calc
      (↑hz.2.unit⁻¹ : ℂ) = (↑hz.2.unit : ℂ)⁻¹ := by simp
      _ = (Polynomial.eval₂ z.1.1 z.1.2 P.g)⁻¹ := by
        congr 1
  rw [hinv]
  have heq :
      (Polynomial.aevalAeval z.1.2
        (Polynomial.eval₂ z.1.1 z.1.2 P.g)⁻¹).toRingHom =
      Polynomial.eval₂RingHom (Polynomial.eval₂RingHom z.1.1.toRingHom z.1.2)
        (Polynomial.eval₂ z.1.1 z.1.2 P.g)⁻¹ := by
    ext b <;> simp [Polynomial.aevalAeval, Polynomial.aevalAevalEquiv,
      Polynomial.aeval_def, RingHom.algebraMap_toAlgebra]
  exact DFunLike.congr_fun heq q

lemma continuous_standardEtale_bivariate_evaluation
    (q : (complexPolynomialRing n)[X][X]) :
    Continuous (fun z : standardEtalePointSpace P ↦
      Polynomial.eval₂
        (Polynomial.eval₂RingHom z.1.1 z.1.2)
        (Polynomial.eval₂ z.1.1 z.1.2 P.g)⁻¹ q) := by
  have hg : Continuous (fun z : standardEtalePointSpace P ↦
      Polynomial.eval₂ z.1.1 z.1.2 P.g) :=
    (continuous_eval₂_varying P.g).comp continuous_subtype_val
  have hginv : Continuous (fun z : standardEtalePointSpace P ↦
      (Polynomial.eval₂ z.1.1 z.1.2 P.g)⁻¹) :=
    hg.inv₀ fun z ↦ z.2.2
  induction q using Polynomial.induction_on' with
  | add q r hq hr =>
      rw [show (fun z : standardEtalePointSpace P ↦
          Polynomial.eval₂ (Polynomial.eval₂RingHom z.1.1 z.1.2)
            (Polynomial.eval₂ z.1.1 z.1.2 P.g)⁻¹ (q + r)) =
          (fun z ↦
            Polynomial.eval₂ (Polynomial.eval₂RingHom z.1.1 z.1.2)
              (Polynomial.eval₂ z.1.1 z.1.2 P.g)⁻¹ q +
            Polynomial.eval₂ (Polynomial.eval₂RingHom z.1.1 z.1.2)
              (Polynomial.eval₂ z.1.1 z.1.2 P.g)⁻¹ r) by
        funext z
        simp]
      exact hq.add hr
  | monomial k a =>
      rw [show (fun z : standardEtalePointSpace P ↦
          Polynomial.eval₂ (Polynomial.eval₂RingHom z.1.1 z.1.2)
            (Polynomial.eval₂ z.1.1 z.1.2 P.g)⁻¹ (Polynomial.monomial k a)) =
          (fun z ↦ Polynomial.eval₂ z.1.1 z.1.2 a *
            (Polynomial.eval₂ z.1.1 z.1.2 P.g)⁻¹ ^ k) by
        funext z
        simp]
      exact ((continuous_eval₂_varying a).comp continuous_subtype_val).mul (hginv.pow k)

lemma continuous_standardEtalePointToAlgHom :
    Continuous (standardEtalePointToAlgHom P) := by
  rw [continuous_induced_rng]
  refine continuous_pi fun r ↦ ?_
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective r
  simpa only [Function.comp_apply, standardEtalePointToAlgHom_mk] using
    continuous_standardEtale_bivariate_evaluation P q

/-- 从标准平展代数出发的同态所带的逐点收敛拓扑与
显式根数据上的拓扑相同。 -/
def standardEtalePointHomeomorph :
    (P.Ring →ₐ[ℂ] ℂ) ≃ₜ standardEtalePointSpace P where
  toEquiv := standardEtalePointEquiv P
  continuous_toFun := continuous_algHomToStandardEtalePoint P
  continuous_invFun := continuous_standardEtalePointToAlgHom P

/-- 用通常的复坐标写出的标准平展方程组。 -/
abbrev standardEtaleCoordinateSpace :=
  { vx : ((Fin n → ℂ) × ℂ) //
    Polynomial.eval₂ (MvPolynomial.aeval (R := ℂ) vx.1).toRingHom vx.2 P.f = 0 ∧
      Polynomial.eval₂ (MvPolynomial.aeval (R := ℂ) vx.1).toRingHom vx.2 P.g ≠ 0 }

/-- 将标准平展根数据中的多项式环同态替换为各变量的取值
组成的元组。 -/
def standardEtalePointCoordinateHomeomorph :
    standardEtalePointSpace P ≃ₜ standardEtaleCoordinateSpace P :=
  ((mvPolynomialAlgHomHomeomorph n).prodCongr (Homeomorph.refl ℂ)).subtype fun z ↦ by
    have h := (mvPolynomialAlgHomEquiv n).left_inv z.1
    simpa [mvPolynomialAlgHomHomeomorph, mvPolynomialAlgHomEquiv] using
      congrArg (fun φ : complexPolynomialRing n →ₐ[ℂ] ℂ ↦
        (Polynomial.eval₂ φ z.2 P.f = 0 ∧ Polynomial.eval₂ φ z.2 P.g ≠ 0)) h.symm

/-- 将标准平展代数的复点集视为通常复坐标下
相应方程组的解集。 -/
def standardEtaleCoordinateHomeomorph :
    (P.Ring →ₐ[ℂ] ℂ) ≃ₜ standardEtaleCoordinateSpace P :=
  (standardEtalePointHomeomorph P).trans (standardEtalePointCoordinateHomeomorph P)

end

end ComplexAlgHom
end

end

end OAI.AlgebraicGeometry.ComplexPoint.StandardEtale
