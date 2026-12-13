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
module
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
public import Mathlib
import OAI.NumberTheory.Transcendence.MixedTate.HoffmanBasis
import OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Series

/-!
# Zagier 的多重 ζ 值猜想

*参考文献*
- [Za94] Zagier, Don. 《ζ 函数值及其应用》。
  载《第一届欧洲数学大会（巴黎，1992 年 7 月 6 至 10 日）论文集》第二卷，特邀报告（第二部分）。巴塞尔，Birkhäuser Basel，1994 年。
- [Co18] Combariza, Germán AG. 《关于多重 ζ 值的几个猜想》。
  ACM Communications in Computer Algebra 52.1 (2018), 11–20.
- [Te02] T. Terasoma. 《混合 Tate 动机与多重 ζ 值》。Invent. Math., 149(2), 339–369, 2002.
- [DG05] P. Deligne 和 A. Goncharov. 《混合 Tate 动机基本群》。Ann. Sci.
  Ecole Norm. Sup. (4), 38(1), 1–56, 2005.
- [OEIS A000931](https://oeis.org/A000931)
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MixedTate.ZagierMZV

open Finset BigOperators

/--
多重 ζ 值 $\zeta(s_1, s_2, \ldots, s_k)$ 定义为
$$\zeta(s_1, \ldots, s_k) = \sum_{n_1 > n_2 > \cdots > n_k > 0}
\frac{1}{n_1^{s_1} n_2^{s_2} \cdots n_k^{s_k}}.$$
参数是一个由正自然数组成的列表。首项至少为 2 时，该值有良好定义（即级数收敛），
但这里对所有输入都给出定义。
空表满足 `multiZeta [] = 1`（采用空积等于一的约定）。
-/
noncomputable def multiZeta : List ℕ → ℝ
  | [] => 1
  | s :: rest => ∑' n : ℕ, (1 / (n + 1 : ℝ) ^ s) * multiZeta.aux rest n
where
  /-- `multiZeta` 的辅助函数，用于计算内层和
  $\sum_{n_2 > \cdots > n_k > 0, n_2 < \text{bound}} \frac{1}{n_2^{s_2} \cdots n_k^{s_k}}$。 -/
  aux : List ℕ → ℕ → ℝ
  | [], _ => 1
  | s :: rest, bound => ∑ m ∈ Finset.range bound, (1 / (m + 1 : ℝ) ^ s) * aux rest m

/-- 多重 ζ 值的指标 $(s_1, \ldots, s_k)$ 的*权*为 $s_1 + \cdots + s_k$。 -/
def weight (s : List ℕ) : ℕ := s.sum

/--
若多重 ζ 值的指标为空表，或首项至少为 2 且所有项均为正数，
则称该指标为*容许的*。对空表的约定保证 $\mathcal{Z}_0 = \mathbb{Q}$。
-/
def AdmissibleIndex : List ℕ → Prop
  | [] => True
  | s₁ :: rest => 1 < s₁ ∧ ∀ sᵢ ∈ rest, 0 < sᵢ

/-- 所有权为 $n$ 的多重 ζ 值组成的集合。 -/
def mzvSetOfWeight (n : ℕ) : Set ℝ :=
  multiZeta '' {s | AdmissibleIndex s ∧ weight s = n}

/-- 由所有权为 $n$ 的多重 ζ 值在 $\mathbb{R}$ 中张成的 $\mathbb{Q}$-子模。 -/
noncomputable def mzvSpanOfWeight (n : ℕ) : Submodule ℚ ℝ :=
  Submodule.span ℚ (mzvSetOfWeight n)

/--
Zagier 猜想中的维数序列 $d_n$ 由初值 $d_0 = 1$、$d_1 = 0$、$d_2 = 1$
及递推式 $d_n = d_{n-2} + d_{n-3}$（$n \geq 3$）确定。
-/
def zagierDim : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | 2 => 1
  | (n + 3) => zagierDim (n + 1) + zagierDim n

open Hoffman.SeriesProof Filter Topology

/-- 这两种约定分别将最大的求和指标放在相反的两端。 -/
private lemma admissible_reverse (s : List ℕ) :
    Hoffman.Admissible s.reverse ↔ AdmissibleIndex s := by
  cases s with
  | nil => simp [AdmissibleIndex]
  | cons k s =>
    rw [List.reverse_cons, AdmissibleIndex]
    constructor
    · rintro ⟨hpos, hlast⟩
      exact ⟨hlast k (by simp), fun i hi => hpos i (by simp [hi])⟩
    · rintro ⟨hk, hs⟩
      constructor
      · intro i hi
        rcases List.mem_append.mp hi with h | h
        · exact hs i (List.mem_reverse.mp h)
        · exact (List.mem_singleton.mp h).symm ▸ (by omega : 0 < k)
      · intro i hi
        simp at hi
        omega

/-- 有界的内层和就是将指标次序反转后得到的 Hoffman 部分和。 -/
private lemma aux_eq (s : List ℕ) (n : ℕ) :
    multiZeta.aux s n = partialValue s.reverse.get n := by
  induction s generalizing n with
  | nil => exact (partialValue_empty _ _).symm
  | cons k s ih =>
    rw [List.reverse_cons]
    induction n with
    | zero => simp [multiZeta.aux, partial_append_zero]
    | succ n hn =>
      rw [multiZeta.aux] at hn
      rw [multiZeta.aux, sum_range_succ, hn, ih]
      rw [eq_add_of_sub_eq' (partial_append_diff s.reverse k n), one_div, mul_comm,
        div_eq_mul_inv]

private lemma multiZeta_eq {s : List ℕ} (hs : AdmissibleIndex s) :
    multiZeta s = Hoffman.mzv s.reverse := by
  cases s with
  | nil => simp [multiZeta]
  | cons k s =>
    have ha := (admissible_reverse _).mpr hs
    have hsum : HasSum (Hoffman.mzvTerm (k :: s).reverse)
        (Hoffman.mzv (k :: s).reverse) := ha.hasSum.summable.hasSum
    rw [multiZeta]
    apply HasSum.tsum_eq
    refine (hasSum_iff_tendsto_nat_of_nonneg (fun n => ?_) _).mpr ?_
    · rw [aux_eq, partialValue]
      exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => prod_nonneg fun _ _ => by positivity)
    · change Tendsto (fun n => multiZeta.aux (k :: s) n) atTop _
      simp_rw [aux_eq]
      exact hsum.comp (tendsto_box _)

/-- 将实线性张成空间嵌入 ℂ，保持其在有理数域上的维数不变。 -/
private lemma finrank_eq (n : ℕ) :
    Module.finrank ℚ (mzvSpanOfWeight n) = Module.finrank ℚ (Hoffman.mzvSpace ℚ n) := by
  let f := (IsScalarTower.toAlgHom ℚ ℝ ℂ).toLinearMap
  have hf : Function.Injective f := Complex.ofReal_injective
  rw [(Submodule.equivMapOfInjective f hf (mzvSpanOfWeight n)).finrank_eq]
  have he : f '' mzvSetOfWeight n =
      {z | ∃ s, Hoffman.Admissible s ∧ s.sum = n ∧ (Hoffman.mzv s : ℂ) = z} := by
    ext z
    constructor
    · rintro ⟨_, ⟨s, ⟨ha, hw⟩, rfl⟩, rfl⟩
      exact ⟨s.reverse, (admissible_reverse s).mpr ha, by simpa [weight] using hw,
        congrArg Complex.ofReal (multiZeta_eq ha).symm⟩
    · rintro ⟨s, ha, hw, rfl⟩
      have h : AdmissibleIndex s.reverse := (admissible_reverse _).mp (by simpa)
      refine ⟨multiZeta s.reverse, ⟨s.reverse, ⟨h, by simpa [weight]⟩, rfl⟩, ?_⟩
      rw [multiZeta_eq h, List.reverse_reverse]
      rfl
  rw [mzvSpanOfWeight, Submodule.map_span, he]
  rfl

open PowerSeries in
private lemma coeff_eq (n : ℕ) :
    coeff n ((1 - X ^ 2 - X ^ 3 : PowerSeries ℚ)⁻¹) = (zagierDim n : ℚ) := by
  let P := (1 - X ^ 2 - X ^ 3 : PowerSeries ℚ)⁻¹
  have hp : (1 - X ^ 2 - X ^ 3) * P = 1 := PowerSeries.mul_inv_cancel _ (by simp)
  have h (m : ℕ) := congrArg (coeff m) hp
  simp only [sub_mul, one_mul, map_sub, coeff_X_pow_mul', coeff_one] at h
  change coeff n P = _
  have h0 : coeff 0 P = 1 := by simpa using h 0
  induction n using zagierDim.induct with
  | case1 => simpa [zagierDim] using h0
  | case2 => simpa [zagierDim] using h 1
  | case3 => simpa [zagierDim, h0, sub_eq_zero] using h 2
  | case4 n ih1 ih2 =>
    have hn := h (n + 3)
    rw [zagierDim, Nat.cast_add, ← ih1, ← ih2]
    simp [show 2 ≤ n + 3 by omega] at hn
    linarith

/--
**Zagier 猜想**

权为 $n$ 的全体多重 ζ 值张成的向量空间在 $\mathbb{Q}$ 上的维数
等于 $d_n$，其中 $d_n$ 为 Zagier 维数序列，满足
$d_0 = 1$、$d_1 = 0$、$d_2 = 1$，且对 $n \geq 3$ 有 $d_n = d_{n-2} + d_{n-3}$。
-/
theorem zagier_conjecture :
    ∀ n : ℕ, Module.finrank ℚ (mzvSpanOfWeight n) = zagierDim n := by
  intro n
  rw [finrank_eq]
  exact_mod_cast ((Hoffman.hoffman_basis.1.2.2 n).2.trans (coeff_eq n))

end OAI.NumberTheory.Transcendence.MixedTate.ZagierMZV
