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
import Mathlib.Basic.Complex.Basic
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.QuasiFinite.Basic
import Mathlib.RingTheory.RingHom.StandardSmooth

import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Unramified.LocalStructure

namespace OAI.Algebra.RingTheory.SmoothKrullDimension

open _root_.Algebra
open _root_.MvPolynomial
open _root_.RingHom

/-!
# 拟有限或标准光滑环同态下的 Krull 维数

拟有限代数的素理想链不能比基环的更长。因此，素谱间的比较映射
严格单调，Krull 维数不会增加。如果该代数还平坦，
则每个素理想的高度等于它在基环中收缩所得素理想的高度。

相对维数为 `d` 的标准光滑环同态可经由 `d` 元多项式环
分解，因此目标环的 Krull 维数至多为源环的 Krull 维数加 `d`。如果基域满足
任意有限生成代数的极大理想的剩余域都等于基域自身这一条件，
则上界取等号。这里通过 Jacobson 环的论证把这一结论应用于 `ℂ`。
-/

noncomputable section

open _root_.CategoryTheory _root_.Topology

section

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- 对拟有限代数，素理想的收缩严格单调。 -/
lemma QuasiFinite.strictMono_primeSpectrumComap [QuasiFinite R S] :
    StrictMono (PrimeSpectrum.comap (algebraMap R S)) := by
  intro P Q hPQ
  have hle : P.asIdeal.under R ≤ Q.asIdeal.under R := Ideal.comap_mono hPQ.le
  refine lt_of_le_of_ne hle ?_
  intro heq
  have heq' : P.asIdeal.under R = Q.asIdeal.under R := by
    simpa [Ideal.under] using congrArg PrimeSpectrum.asIdeal heq
  have hPQeq : P.asIdeal = Q.asIdeal :=
    QuasiFinite.eq_of_le_of_under_eq (R := R) P.asIdeal Q.asIdeal hPQ.le heq'
  exact hPQ.ne (PrimeSpectrum.ext hPQeq)

/-- 拟有限代数的 Krull 维数不超过其基环的 Krull 维数。 -/
lemma QuasiFinite.ringKrullDim_le [QuasiFinite R S] :
    ringKrullDim S ≤ ringKrullDim R := by
  rw [ringKrullDim, ringKrullDim]
  exact Order.krullDim_le_of_strictMono _ _root_.OAI.Algebra.RingTheory.SmoothKrullDimension.QuasiFinite.strictMono_primeSpectrumComap

/-- 平坦拟有限代数的每个素理想在收缩下高度不变。 -/
lemma QuasiFinite.height_eq_height_under [QuasiFinite R S] [Module.Flat R S]
    (P : Ideal S) [P.IsPrime] :
    P.height = (P.under R).height := by
  calc
    P.height = Order.height (⟨P, inferInstance⟩ : PrimeSpectrum S) :=
      PrimeSpectrum.height_eq_orderHeight (⟨P, inferInstance⟩ : PrimeSpectrum S)
    _ = Order.height
        (PrimeSpectrum.comap (algebraMap R S) (⟨P, inferInstance⟩ : PrimeSpectrum S)) := by
      apply Order.height_eq_of_strictMono (PrimeSpectrum.comap (algebraMap R S))
        _root_.OAI.Algebra.RingTheory.SmoothKrullDimension.QuasiFinite.strictMono_primeSpectrumComap
      intro Q p hp
      have hp' : p.asIdeal < Q.asIdeal.under R := by
        have hp'' : p.asIdeal <
            (PrimeSpectrum.comap (algebraMap R S) Q).asIdeal := hp
        simpa only [PrimeSpectrum.comap_asIdeal] using hp''
      obtain ⟨Q', hQ'Q, hQ'prime, hQ'over⟩ :=
        Q.asIdeal.exists_ideal_lt_liesOver_of_lt
          (R := R) (p := p.asIdeal) (q := Q.asIdeal.under R) hp'
      refine ⟨⟨Q', hQ'prime⟩, hQ'Q, ?_⟩
      apply PrimeSpectrum.ext
      simpa [Ideal.under] using hQ'over.over.symm
    _ = (P.under R).height := by
      rw [show (P.under R) =
        (PrimeSpectrum.comap (algebraMap R S)
          (⟨P, inferInstance⟩ : PrimeSpectrum S)).asIdeal from rfl]
      exact (PrimeSpectrum.height_eq_orderHeight
        (PrimeSpectrum.comap (algebraMap R S)
          (⟨P, inferInstance⟩ : PrimeSpectrum S))).symm

end

namespace RingHom
open _root_.RingHom

variable {R S : Type*} [CommRing R] [CommRing S]

/-- 沿以 Jacobson 环为源的有限型环同态收缩极大理想，所得理想仍为极大理想。 -/
lemma FiniteType.isMaximal_comap_of_isJacobsonRing [IsJacobsonRing R] {f : R →+* S}
    (hf : f.FiniteType) (P : Ideal S) [P.IsMaximal] : (P.comap f).IsMaximal := by
  let K := S ⧸ P
  let q : S →+* K := Ideal.Quotient.mk P
  let : Field K := Ideal.Quotient.field P
  have hft : (q.comp f).FiniteType := hf.comp_surjective Ideal.Quotient.mk_surjective
  have hfin : (q.comp f).Finite :=
    RingHom.finite_iff_finiteType_of_isJacobsonRing.mpr hft
  have hmax : ((⊥ : Ideal K).comap (q.comp f)).IsMaximal :=
    Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (q.comp f) hfin.to_isIntegral ⊥
  change (((⊥ : Ideal K).comap q).comap f).IsMaximal at hmax
  have hq : (⊥ : Ideal K).comap q = P := by
    rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
  rwa [hq] at hmax

/-- 相对维数为 `d` 的标准光滑代数的 Krull 维数至多为
基环的维数加 `d`。 -/
lemma IsStandardSmoothOfRelativeDimension.ringKrullDim_le_add {f : R →+* S} {d : ℕ}
    [IsNoetherianRing R]
    (hf : f.IsStandardSmoothOfRelativeDimension d) :
    ringKrullDim S ≤ ringKrullDim R + d := by
  obtain ⟨g, _, hg⟩ := hf.exists_etale_mvPolynomial
  let : Algebra (MvPolynomial (Fin d) R) S := g.toAlgebra
  let : Algebra.Etale (MvPolynomial (Fin d) R) S :=
    RingHom.etale_algebraMap.mp hg
  calc
    ringKrullDim S ≤ ringKrullDim (MvPolynomial (Fin d) R) :=
      _root_.OAI.Algebra.RingTheory.SmoothKrullDimension.QuasiFinite.ringKrullDim_le
    _ = ringKrullDim R + d := by
      simp

/-- 相对维数为 `d` 的标准光滑复代数的 Krull 维数至多为
`d`。 -/
lemma IsStandardSmoothOfRelativeDimension.ringKrullDim_le_complex {S : Type*} [CommRing S]
    {f : ℂ →+* S} {d : ℕ} (hf : f.IsStandardSmoothOfRelativeDimension d) :
    ringKrullDim S ≤ d := by
  simpa only [ringKrullDim_eq_zero_of_field, WithBot.coe_zero, zero_add] using
    (_root_.OAI.Algebra.RingTheory.SmoothKrullDimension.RingHom.IsStandardSmoothOfRelativeDimension.ringKrullDim_le_add hf)

end RingHom

namespace MvPolynomial
open _root_.MvPolynomial

/-- 域上 `d` 元多项式环的每个极大理想的高度都为 `d`。 -/
lemma height_eq_fin_of_isMaximal (K : Type*) [Field K] (d : ℕ)
    (P : Ideal (MvPolynomial (Fin d) K)) [P.IsMaximal] : P.height = d := by
  induction d with
  | zero =>
      have hle : (↑P.height : WithBot ℕ∞) ≤
          ringKrullDim (MvPolynomial (Fin 0) K) :=
        Ideal.height_le_ringKrullDim_of_ne_top Ideal.IsPrime.ne_top'
      simp only [MvPolynomial.ringKrullDim_of_isNoetherianRing,
        ringKrullDim_eq_zero_of_field, ENat.card_eq_coe_fintype_card, Fintype.card_fin,
        Nat.cast_zero, WithBot.coe_zero, zero_add] at hle
      exact le_antisymm (WithBot.coe_le_coe.mp hle) bot_le
  | succ n ih =>
      let e : MvPolynomial (Fin (n + 1)) K ≃+* Polynomial (MvPolynomial (Fin n) K) :=
        (MvPolynomial.finSuccEquiv K n).toRingEquiv
      let Q : Ideal (Polynomial (MvPolynomial (Fin n) K)) := P.map e
      let : Q.IsMaximal := Ideal.map_isMaximal_of_equiv e
      have hunder : (Q.under (MvPolynomial (Fin n) K)).IsMaximal := by
        change (Q.comap (Polynomial.C : MvPolynomial (Fin n) K →+*
          Polynomial (MvPolynomial (Fin n) K))).IsMaximal
        exact Polynomial.isMaximal_comap_C_of_isJacobsonRing
          (R := MvPolynomial (Fin n) K) Q
      calc
        P.height = Q.height := (RingEquiv.height_map e P).symm
        _ = (Q.under (MvPolynomial (Fin n) K)).height + 1 :=
          Polynomial.height_eq_height_add_one _ Q
        _ = n + 1 := by rw [ih (Q.under (MvPolynomial (Fin n) K))]

end MvPolynomial

namespace RingHom
open _root_.RingHom

/-- 相对维数为 `d` 的非零标准光滑复代数的 Krull 维数
恰为 `d`。

仅凭这一整体等式还得不到逐点的悬链维数公式。 -/
lemma IsStandardSmoothOfRelativeDimension.ringKrullDim_eq_complex {S : Type*} [CommRing S]
    [Nontrivial S] {f : ℂ →+* S} {d : ℕ}
    (hf : f.IsStandardSmoothOfRelativeDimension d) : ringKrullDim S = d := by
  obtain ⟨g, _, hg⟩ := hf.exists_etale_mvPolynomial
  let : Algebra (MvPolynomial (Fin d) ℂ) S := g.toAlgebra
  let : Algebra.Etale (MvPolynomial (Fin d) ℂ) S :=
    RingHom.etale_algebraMap.mp hg
  obtain ⟨P, hP⟩ := Ideal.exists_maximal S
  let : P.IsMaximal := hP
  have hfiniteType : (algebraMap (MvPolynomial (Fin d) ℂ) S).FiniteType :=
    RingHom.finiteType_algebraMap.mpr inferInstance
  have hunder : (P.under (MvPolynomial (Fin d) ℂ)).IsMaximal :=
    (_root_.OAI.Algebra.RingTheory.SmoothKrullDimension.RingHom.FiniteType.isMaximal_comap_of_isJacobsonRing hfiniteType) P
  have hheight : P.height = d := by
    rw [_root_.OAI.Algebra.RingTheory.SmoothKrullDimension.QuasiFinite.height_eq_height_under (R := MvPolynomial (Fin d) ℂ)]
    exact _root_.OAI.Algebra.RingTheory.SmoothKrullDimension.MvPolynomial.height_eq_fin_of_isMaximal ℂ d
      (P.under (MvPolynomial (Fin d) ℂ))
  apply le_antisymm (_root_.OAI.Algebra.RingTheory.SmoothKrullDimension.RingHom.IsStandardSmoothOfRelativeDimension.ringKrullDim_le_complex hf)
  change (↑(d : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim S
  have hlower : (↑P.height : WithBot ℕ∞) ≤ ringKrullDim S :=
    Ideal.height_le_ringKrullDim_of_ne_top Ideal.IsPrime.ne_top'
  rwa [← hheight]

end RingHom

end

end OAI.Algebra.RingTheory.SmoothKrullDimension
