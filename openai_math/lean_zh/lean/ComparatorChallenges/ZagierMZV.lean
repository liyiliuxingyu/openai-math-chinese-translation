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

/--
**Zagier 猜想**

权为 $n$ 的全体多重 ζ 值张成的向量空间在 $\mathbb{Q}$ 上的维数
等于 $d_n$，其中 $d_n$ 为 Zagier 维数序列，满足
$d_0 = 1$、$d_1 = 0$、$d_2 = 1$，且对 $n \geq 3$ 有 $d_n = d_{n-2} + d_{n-3}$。
-/
theorem zagier_conjecture :
    ∀ n : ℕ, Module.finrank ℚ (mzvSpanOfWeight n) = zagierDim n := by
  sorry

end OAI.NumberTheory.Transcendence.MixedTate.ZagierMZV
