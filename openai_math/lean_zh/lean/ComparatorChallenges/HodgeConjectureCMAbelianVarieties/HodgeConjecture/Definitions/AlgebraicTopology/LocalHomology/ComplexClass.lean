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
import HodgeConjecture.Lemmas.AlgebraicTopology.LocalHomology.FundamentalClass
import HodgeConjecture.Lemmas.LinearAlgebra.ComplexOrientation
import HodgeConjecture.Mathlib.Topology.Category.TopPair
import Mathlib.Analysis.Complex.Basic

namespace OAI.AlgebraicTopology.LocalHomology.ComplexClass

/-!
# 标准复局部类

本文件将每个复坐标的实部和虚部相邻排列，从而将 `ℂ^p` 等同于
一个有序实坐标空间。再将显式给出的标准局部循环转移到
`H_{2p}(ℂ^p, ℂ^p ∖ {0}; R)`。这样便由复坐标构造出复定向，
无需另行给定定向数据。
-/

open _root_.CategoryTheory

noncomputable section

section
namespace Singular

variable (R : Type) [CommRing R]

/-- 给定自然数 `p`，这个同胚 `ℂ^p ≃ ℝ^{2p}` 把每个复坐标映到它的
实部和虚部，依次排列为 `(Re z₀, Im z₀, Re z₁, Im z₁, …)`。该
次序确定了复定向的约定。 -/
def complexRealHomeomorph (p : ℕ) : (Fin p → ℂ) ≃ₜ (Fin (p * 2) → ℝ) :=
  (_root_.OAI.LinearAlgebra.Foundations.ComplexOrientation.Complex.piCoordCLE p).toHomeomorph

/-- 给定自然数 `p`，将每个复坐标拆分成相邻排列的实部和虚部，
便得到空间对的同构 `(ℂ^p, ℂ^p \ {0}) ≅ (ℝ^{2p}, ℝ^{2p} \ {0})`。 -/
def standardComplexRealPairIso (p : ℕ) :
    _root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℂ p ≅ _root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ (p * 2) :=
  _root_.OAI.Topology.Category.TopPairOf.TopPair.isoOfSubset (complexRealHomeomorph p) fun _ =>
    not_congr (_root_.OAI.LinearAlgebra.Foundations.ComplexOrientation.Complex.piCoordCLE p).map_eq_zero_iff

/-- 设 `R` 为交换环，`p` 为自然数。这个同构 `H_{2p}(ℂ^p, ℂ^p \ {0};
R) ≅ H_{2p}(ℝ^{2p}, ℝ^{2p} \ {0}; R)` 由将各坐标的实部和
虚部依次相邻排列的坐标映射诱导。 -/
def standardComplexRealRelativeHomologyIso (p : ℕ) :
    -- `H_{2p}(ℂ^p, ℂ^p \ {0}; R) ≅ H_{2p}(ℝ^{2p}, ℝ^{2p} \ {0}; R)`.
    _root_.OAI.AlgebraicTopology.Singular.Cohomology.RelativeHomology R (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℂ p) (p * 2) ≅
      _root_.OAI.AlgebraicTopology.Singular.Cohomology.RelativeHomology R (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℝ (p * 2)) (p * 2) :=
  (_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeHomologyFunctor R (p * 2)).mapIso (standardComplexRealPairIso p)

/-- 设 `R` 为交换环，`p` 为自然数。`H_{2p}(ℂ^p, ℂ^p \ {0};
R)` 中的这个类由 `ℝ^{2p}` 中的仿射单纯形转移而来，其有序顶点依次为各标准基向量
和 `(-1, …, -1)`，系数为 `1`。转移时将每个复坐标的实部和虚部
相邻排列，从而确定复局部类的归一化约定。 -/
def standardComplexLocalClass (p : ℕ) :
    -- `H_{2p}(ℂ^p, ℂ^p \ {0}; R)` 的复定向生成元。
    _root_.OAI.AlgebraicTopology.Singular.Cohomology.RelativeHomology R (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℂ p) (2 * p) :=
  (Nat.mul_comm p 2) ▸
    (standardComplexRealRelativeHomologyIso R p).inv.hom (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.standardLocalClass R (p * 2))

end Singular
end

end

end OAI.AlgebraicTopology.LocalHomology.ComplexClass
