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
import HodgeConjecture.Mathlib.Algebra.PolynomialCatenary
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.QuasiFinite.Basic

import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.LocalRing.ResidueField.Instances
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.NoetherNormalization

namespace OAI.Algebra.RingTheory.TranscendenceDegreeKrullDimension

open _root_.Algebra

/-!
# 域上的 Krull 维数与超越次数

对于域上的有限生成整环，其 Krull 维数等于
其分式域的超越次数。因此，两者均可用于计算模素理想所得商环的维数，
该商环的超越次数等于相应素理想处剩余域的超越次数。

拟有限代数不改变剩余域的超越次数，所以在有限生成代数的情形下，
它也不改变模素理想所得商环的维数。这给出了光滑复概形的
链状维数公式中交换代数方面的结论。
-/

noncomputable section

open _root_.Ideal _root_.MvPolynomial

section

variable {k A : Type} [Field k] [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A]

/-- 域上的有限型整环具有有限的 Krull 维数，且该维数等于整环的
超越次数。对应的自然数由 Noether 规范化得到。 -/
lemma FiniteType.exists_ringKrullDim_eq_and_trdeg_eq :
    ∃ n : ℕ, ringKrullDim A = n ∧ Algebra.trdeg k A = n := by
  obtain ⟨n, g, hg, hfinite⟩ := exists_finite_inj_algHom_of_fg k A
  let : Algebra (MvPolynomial (Fin n) k) A := g.toAlgebra
  let : FaithfulSMul (MvPolynomial (Fin n) k) A :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hg
  let : Algebra.IsIntegral (MvPolynomial (Fin n) k) A :=
    ⟨hfinite.to_isIntegral⟩
  refine ⟨n, ?_, ?_⟩
  · rw [_root_.OAI.Algebra.Foundations.PolynomialCatenaryT.PolynomialCatenary.ringKrullDim_eq_of_isIntegral_of_injective hg,
      MvPolynomial.ringKrullDim_of_isNoetherianRing,
      ringKrullDim_eq_zero_of_field, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    simp
  · have h := trdeg_add_eq k (MvPolynomial (Fin n) k) (A := A)
    have hzero : Algebra.trdeg (MvPolynomial (Fin n) k) A = 0 := trdeg_eq_zero
    rw [hzero, add_zero, MvPolynomial.trdeg_of_isDomain,
      Cardinal.mk_fin, Cardinal.lift_id] at h
    exact h.symm

variable {R : Type} [CommRing R] [Algebra k R]

/-- 从模素理想所得的商环过渡到其分式域保持超越次数不变。 -/
lemma trdeg_quotient_eq_residueField (P : Ideal R) [P.IsPrime] :
    Algebra.trdeg k (R ⧸ P) = Algebra.trdeg k P.ResidueField := by
  have h := trdeg_add_eq k (R ⧸ P) (A := P.ResidueField)
  have hzero : Algebra.trdeg (R ⧸ P) P.ResidueField = 0 := trdeg_eq_zero
  rw [hzero, add_zero] at h
  exact h

variable {S : Type} [CommRing S] [Algebra k S] [Algebra R S]
  [IsScalarTower k R S] [Algebra.QuasiFinite R S]

/-- 拟有限映射在素理想及其收缩所对应的剩余域之间诱导代数扩张，
因此二者在基域上的超越次数相等。 -/
lemma QuasiFinite.trdeg_residueField_eq (P : Ideal S) [P.IsPrime] :
    Algebra.trdeg k P.ResidueField =
      Algebra.trdeg k (P.under R).ResidueField := by
  let q : Ideal R := P.under R
  let : Algebra (Localization.AtPrime q) (Localization.AtPrime P) :=
    Localization.AtPrime.algebraOfLiesOver q P
  have h := trdeg_add_eq k q.ResidueField (A := P.ResidueField)
  have hzero : Algebra.trdeg q.ResidueField P.ResidueField = 0 := trdeg_eq_zero
  rw [hzero, add_zero] at h
  exact h.symm

variable [Algebra.FiniteType k R] [Algebra.FiniteType k S]

include k in
/-- 域上有限型代数之间的拟有限映射保持模相应素理想
所得商环的 Krull 维数。 -/
lemma QuasiFinite.ringKrullDim_quotient_eq (P : Ideal S) [P.IsPrime] :
    ringKrullDim (S ⧸ P) = ringKrullDim (R ⧸ P.under R) := by
  let q : Ideal R := P.under R
  obtain ⟨n, hnDim, hnTrdeg⟩ :=
    _root_.OAI.Algebra.RingTheory.TranscendenceDegreeKrullDimension.FiniteType.exists_ringKrullDim_eq_and_trdeg_eq (k := k) (A := R ⧸ q)
  obtain ⟨m, hmDim, hmTrdeg⟩ :=
    _root_.OAI.Algebra.RingTheory.TranscendenceDegreeKrullDimension.FiniteType.exists_ringKrullDim_eq_and_trdeg_eq (k := k) (A := S ⧸ P)
  have htr : Algebra.trdeg k (S ⧸ P) = Algebra.trdeg k (R ⧸ q) :=
    (trdeg_quotient_eq_residueField (k := k) P).trans
      ((_root_.OAI.Algebra.RingTheory.TranscendenceDegreeKrullDimension.QuasiFinite.trdeg_residueField_eq (k := k) (R := R) P).trans
        (trdeg_quotient_eq_residueField (k := k) q).symm)
  have hmnCard : (m : Cardinal) = (n : Cardinal) :=
    hmTrdeg.symm.trans (htr.trans hnTrdeg)
  have hmn : m = n := by exact_mod_cast hmnCard
  rw [hmDim, hnDim, hmn]

end

end

end OAI.Algebra.RingTheory.TranscendenceDegreeKrullDimension
