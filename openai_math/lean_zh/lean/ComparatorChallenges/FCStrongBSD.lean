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

This file was modified.
-/
/-
所复制的 Mathlib 源码由 Edison Xie 和 David Kurniadi Angdinata 编写。版权所有 © 2026 年 Edison Xie，保留所有权利，按 LICENSE 所述的 Apache 2.0 许可证发布。原署名如下。
Copyright (c) 2026 Edison Xie. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edison Xie, David Kurniadi Angdinata
-/
/- 改编所据的 Tau Ceti 定义的版权归 2026 年 Tau Ceti 贡献者所有，
依 Apache 许可证 2.0 版发布。 -/
module
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
public import Mathlib

/-!
# ℚ 上的强 Birch–Swinnerton-Dyer 猜想

改编自 `FormalConjectures/Millennium/BSD.lean`，将所需的定义从
`FormalConjecturesForMathlib` 和 `HasseWeil` 直接写入本文件。
-/

@[expose] public noncomputable section

namespace HasseWeil

variable {K : Type*} [Field K] [NumberField K]

/-- 如果 `L` 在 $\mathbb{C}$ 上亚纯，且在 $\operatorname{Re} s > 3/2$ 上
与 `E.LSeries` 相等，则称 `E` 的 $L$ 级数具有亚纯延拓 `L`。
这个半平面内级数绝对收敛。 -/
def HasMeromorphicContinuation (E : WeierstrassCurve K) (L : ℂ → ℂ) : Prop :=
  Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s

end HasseWeil

namespace WeierstrassCurve

open NumberField IsDedekindDomain

variable {K : Type*} [Field K] [NumberField K]

/-- 极小模型的判别式在 `v` 处的赋值。 -/
def minimalDiscriminantExponent (W : WeierstrassCurve K)
    (v : HeightOneSpectrum (𝓞 K)) : ℕ :=
  (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation
    (v.adicCompletion K) ((W⁄(v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat

/-- 极小判别式中有限素位对应的素数幂之积。 -/
def minimalDiscriminant (W : WeierstrassCurve K) : Ideal (𝓞 K) :=
  ∏ᶠ v : HeightOneSpectrum (𝓞 K), v.asIdeal ^ W.minimalDiscriminantExponent v

section Real

variable (W : WeierstrassCurve ℝ)

/-- 三次多项式的平方根的倒数，在该多项式非正处取零。 -/
def realPeriodIntegrand (x : ℝ) : ℝ := (√(W.Ψ₂Sq.eval x))⁻¹

/-- 在整条实曲线上对不变微分的绝对值积分。 -/
def realPeriod : ℝ := 2 * ∫ x, W.realPeriodIntegrand x

end Real

section Complex

variable (W : WeierstrassCurve ℂ)

/-- $\Omega_{\mathbb{C}}$ 在 $x$ 直线上的密度为 $1 / |\Psi_2^2(x)|$。 -/
def complexPeriodIntegrand (x : ℂ) : ℝ := ‖W.Ψ₂Sq.eval x‖⁻¹

/-- 复素位处的局部周期。 -/
def complexPeriod : ℝ := 4 * ∫ x : ℂ, W.complexPeriodIntegrand x

end Complex

section NumberField

open scoped Classical in
/-- 用极小判别式修正的阿基米德周期之积。 -/
def period {K : Type*} [Field K] [NumberField K] (E : WeierstrassCurve K) : ℝ :=
  (|(Algebra.norm ℚ E.Δ : ℝ)| / E.minimalDiscriminant.absNorm) ^ (1 / 12 : ℝ) *
    ∏ v : NumberField.InfinitePlace K,
      if hv : v.IsReal then (E.map <| NumberField.InfinitePlace.embedding_of_isReal hv).realPeriod
        else (E.map v.embedding).complexPeriod

end NumberField

end WeierstrassCurve

namespace WeierstrassCurve.Affine.Point

variable {K : Type*} [DecidableEq K] [Field K] [Height.AdmissibleAbsValues K] {W : Affine K}
  (P Q : W.Point)

/-- 以对数高度 `hₓ` 表示的典范高度 `lim_n 4⁻ⁿhₓ(2ⁿP)`。 -/
def canonicalHeight : ℝ := Filter.atTop.limUnder fun n : ℕ ↦ (2 ^ n • P).naiveHeight / 4 ^ n

/-- 将典范高度极化所得的 Néron–Tate 高度配对。 -/
def neronTatePairing : ℝ := ((P + Q).canonicalHeight - P.canonicalHeight - Q.canonicalHeight) / 2

/-- 任意一族 `K` 有理点上的 Néron–Tate 高度配对的 Gram 矩阵。 -/
def neronTateMatrix {ι : Type*} (P : ι → W.Point) : Matrix ι ι ℝ :=
  @Matrix.gram _ _ ℝ ⟨neronTatePairing⟩ P

variable (W) in
/-- 在 `E(K)` 模去挠子群后的一组有限基上，高度配对的行列式的绝对值。
对于赋予标准高度实例的数域，这就是未归一化的调节子。 -/
def regulator [Module.Finite ℤ (W.Point ⧸ Submodule.torsion ℤ W.Point)] : ℝ :=
  |(neronTateMatrix (Quotient.out ∘ Module.finBasis ℤ (W.Point ⧸ Submodule.torsion ℤ W.Point))).det|

end WeierstrassCurve.Affine.Point

namespace WeierstrassCurve.Projective

open IsDedekindDomain NumberField

/-- 具有整射影代表元且该代表元的约化非奇异的点。 -/
def nonsingularReduction {R : Type*} [CommRing R] [IsLocalRing R] (K : Type*) [CommRing K]
    [Algebra R K] (W : Projective R) : Set (W⁄K).Point :=
  {P : (W⁄K).Point | ∃ q : Fin 3 → R, P.point = ⟦(algebraMap R K <| q ·)⟧ ∧
    (W.map <| IsLocalRing.residue R).Nonsingular (IsLocalRing.residue R <| q ·)}

/-- 整模型的局部玉河数。对极小模型，这就是
通常的玉河数。若有无穷多个不同的平移像，则该数为 0。 -/
def tamagawaNumber {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (K : Type*)
    [Field K] [Algebra R K] [IsFractionRing R K] (W : Projective R) : ℕ :=
  Nat.card <| Set.range fun P : (W⁄K).Point ↦ (P + ·) '' W.nonsingularReduction K

/-- 在所有非阿基米德完备化上，取极小整模型的局部玉河数
之积。若有无穷多个局部因子不等于 1，则该积取 1。 -/
def tamagawaProduct {K : Type*} [Field K] [NumberField K] (W : Projective K) : ℕ :=
  ∏ᶠ v : HeightOneSpectrum <| RingOfIntegers K, tamagawaNumber (v.adicCompletion K)
    (W⁄(v.adicCompletion K) |>.minimal (v.adicCompletionIntegers K) |>.integralModel <|
      v.adicCompletionIntegers K)

end WeierstrassCurve.Projective

namespace ContinuousCohomology

open CategoryTheory

universe u v

/-- 在每个局部 Galois 群上的限制都为零的类。 -/
def tateShafarevich {K : Type u} {V : Type v} [Field K]
    (f : V → Type u) [∀ v, Field (f v)] [∀ v, Algebra K (f v)]
    (A : TopRep ℤ (Field.absoluteGaloisGroup K)) (n : ℕ) :
    AddSubgroup (continuousCohomology n A) :=
  ⨅ v, (map (Field.absoluteGaloisGroup.map (algebraMap K (f v))) (𝟙 _) n).hom.toAddMonoidHom.ker

end ContinuousCohomology

namespace WeierstrassCurve.Affine

open IsDedekindDomain _root_.NumberField

section

variable {K : Type*} [Field K] (W : Affine K)

local instance instTopologicalSpacePointAlgebraicClosureBaseChange_comparatorChallenges :
    TopologicalSpace (W⁄(AlgebraicClosure K)).Point := ⊥
local instance instDiscreteTopologyPointAlgebraicClosureBaseChange_comparatorChallenges :
    DiscreteTopology (W⁄(AlgebraicClosure K)).Point := ⟨rfl⟩

open scoped Classical in
/-- 赋予离散拓扑的几何点集上的自然 Galois 作用。 -/
def galoisRepresentation : TopRep ℤ <| Field.absoluteGaloisGroup K := .of <|
  .ofMonoidHom {
    toFun σ := { __ := (Affine.Point.map (W' := W) σ.toAlgHom).toIntLinearMap }
    map_one' := by ext P; cases P <;> rfl
    map_mul' σ τ := by ext P; cases P <;> rfl }

/-- 一次连续 Galois 上同调群中由下述类构成的子群，
这些类在每个无穷素位和有限素位处的限制都为零。 -/
def tateShafarevich [NumberField K] :
    AddSubgroup <| continuousCohomology 1 W.galoisRepresentation :=
  ContinuousCohomology.tateShafarevich
      (fun v : InfinitePlace K ↦ v.Completion) W.galoisRepresentation 1 ⊓
    ContinuousCohomology.tateShafarevich
      (fun v : HeightOneSpectrum <| 𝓞 K ↦ v.adicCompletion K) W.galoisRepresentation 1

end

open Projective HasseWeil _root_.NumberField

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K] (E : Affine K)

/-- 使用未归一化调节子时的预期首项系数。 -/
def bsdQuotient [E.IsElliptic] [Module.Finite ℤ E.Point] : ℝ :=
  E.period * Point.regulator E * Nat.card E.tateShafarevich * E.toProjective.tamagawaProduct /
      (|(discr K : ℝ)|.sqrt * (Nat.card <| AddCommGroup.torsion E.Point) ^ 2 : ℝ)

/-- 数域上的强 BSD 猜想，其中包括 Tate–Shafarevich 群的有限性。 -/
def StrongBSD [E.IsElliptic] [Module.Finite ℤ E.Point] : Prop := ∃ L : ℂ → ℂ,
  HasMeromorphicContinuation E L ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.Point ∧
    Finite E.tateShafarevich ∧ meromorphicTrailingCoeffAt L 1 = bsdQuotient E

end NumberField

namespace Rat

variable (E : Affine ℚ) [E.IsElliptic]

/-- `ℚ` 上的**强 Birch–Swinnerton-Dyer 猜想**。 -/
theorem strongBSD [Module.Finite ℤ E.Point] : NumberField.StrongBSD E := by
  sorry

end Rat

end WeierstrassCurve.Affine

end
