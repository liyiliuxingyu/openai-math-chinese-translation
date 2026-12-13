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
import HodgeConjecture.Mathlib.Geometry.Convex.StdSimplexMetric

import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology

namespace OAI.AlgebraicTopology.LocalHomology.FundamentalClass

/-!
# 一个标准局部基本循环

本文件构造一个典范的相对奇异循环，给出
`H_d(ℝ^d, ℝ^d ∖ {0}; R)` 中的类。该仿射单纯形的顶点为各标准基向量与
`(-1, ..., -1)`。它的重心是唯一映到原点的点，而它的每个面
都避开原点，因此相对边界为零。

这个显式循环确定了用于归一化局部 Thom 类和
基本类的次序与符号约定。
-/

noncomputable section

open _root_.CategoryTheory Limits
open scoped Simplicial

section
namespace Singular

variable (R : Type) [CommRing R]

/-- 设 `𝕜` 为赋有拓扑的域，`d` 为自然数。这个拓扑空间对由
赋予乘积拓扑的 `𝕜^d` 及其子空间 `𝕜^d \ {0}` 的包含映射组成。 -/
abbrev puncturedPair (𝕜 : Type) [Field 𝕜] [TopologicalSpace 𝕜] (d : ℕ) : TopPair :=
  TopPair.ofSubset (X := TopCat.of (Fin d → 𝕜)) ({0}ᶜ : Set (Fin d → 𝕜))

/-- 设 `M` 为拓扑空间，`W, S ⊆ M` 为子集。这个拓扑空间对由
子空间 `W` 及同样赋予子空间拓扑的 `W \ S` 到其中的包含映射组成。 -/
abbrev neighborhoodSupportComplementPair {M : Type} [TopologicalSpace M] (W S : Set M) :
    TopPair :=
  -- 空间对 `(W, W \ S)`。
  TopPair.ofSubset (X := TopCat.of W) {w | w.1 ∉ S}

/-- 给定自然数 `d`，这个从标准 `d` 单纯形到 `ℝ^d` 的仿射映射的有序
顶点为 `e₀, …, e_{d-1}, (-1, …, -1)`。在重心坐标下，它将 `t` 映到
各坐标为 `t_j - t_d` 的向量。 -/
def standardAffineSimplex (d : ℕ) (t : Convexity.StdSimplex ℝ (Fin (d + 1))) : Fin d → ℝ :=
  fun j => t.weights (Fin.castSucc j) - t.weights (Fin.last d)

-- Mathlib 已证明此结论，但未添加相应标签，因此 `fun_prop` 无法透过 `Convexity.StdSimplex.map` 识别它。
attribute [fun_prop] Convexity.StdSimplex.continuous_map

@[fun_prop]
lemma continuous_standardAffineSimplex (d : ℕ) : Continuous (standardAffineSimplex d) :=
  continuous_pi fun j =>
    (Convexity.StdSimplex.continuous_weights_apply ℝ (Fin.castSucc j)).sub
      (Convexity.StdSimplex.continuous_weights_apply ℝ (Fin.last d))

lemma stdSimplex_map_succAbove_self_zero (n : ℕ) (i : Fin (n + 2))
    (t : Convexity.StdSimplex ℝ (Fin (n + 1))) :
    (Convexity.StdSimplex.map i.succAbove t).weights i = 0 := by
  exact Finsupp.mapDomain_of_notMem_range t.weights i (by simp)

lemma standardAffineSimplex_ne_zero_of_coord_zero (d : ℕ)
    (t : Convexity.StdSimplex ℝ (Fin (d + 1))) (i : Fin (d + 1)) (hi : t.weights i = 0) :
    standardAffineSimplex d t ≠ 0 := by
  intro h
  have hcoord (j : Fin d) : t.weights (Fin.castSucc j) = t.weights (Fin.last d) := by
    have hj := congr_fun h j
    simpa [standardAffineSimplex] using sub_eq_zero.mp hj
  have hlast : t.weights (Fin.last d) = 0 := by
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · exact (hcoord j).symm.trans hi
    · exact hi
  have hall (j : Fin (d + 1)) : t.weights j = 0 := by
    rcases Fin.eq_castSucc_or_eq_last j with ⟨k, rfl⟩ | rfl
    · exact (hcoord k).trans hlast
    · exact hlast
  have hzero : ∑ j, t.weights j = 0 :=
    Finset.sum_eq_zero fun j _ => hall j
  exact zero_ne_one (hzero.symm.trans t.total_of_fintype)

/-- 给定自然数 `d`，这里的奇异 `d` 单纯形取值于 `ℝ^d`，其重心
坐标表达式为 `t ↦ (t_j - t_d)_j`。它的有序顶点依次为各标准基向量
和 `(-1, …, -1)`。 -/
def standardSingularSimplex (d : ℕ) :
    (TopCat.toSSet.obj (puncturedPair ℝ d).fst) _⦋d⦌ :=
  ((puncturedPair ℝ d).fst.toSSetObjEquiv _).symm
    ⟨standardAffineSimplex d, continuous_standardAffineSimplex d⟩

/-- 给定自然数 `n` 和面指标 `i`，这个从标准 `n` 单纯形
到 `ℝ^{n+1} \ {0}` 的连续映射给出某个仿射单纯形的第 `i` 个面，该单纯形的顶点依次为各标准基向量
和 `(-1, …, -1)`。由于有一个重心坐标为
零，这个面避开原点。 -/
def standardFaceMap (n : ℕ) (i : Fin (n + 2)) :
    C(Convexity.StdSimplex ℝ (Fin (n + 1)), ({0}ᶜ : Set (Fin (n + 1) → ℝ))) where
  toFun t := ⟨standardAffineSimplex (n + 1) (Convexity.StdSimplex.map i.succAbove t),
    standardAffineSimplex_ne_zero_of_coord_zero (n + 1) _ i
      (stdSimplex_map_succAbove_self_zero n i t)⟩
  continuous_toFun := by fun_prop

/-- 给定自然数 `n` 和面指标 `i`，这里的奇异 `n` 单纯形取值于 `ℝ^{n+1} \ {0}`，
由有序仿射单纯形删去顶点 `i` 而得。原单纯形的顶点依次为各标准基向量
和 `(-1, …, -1)`。 -/
def standardFaceSimplex (n : ℕ) (i : Fin (n + 2)) :
    (TopCat.toSSet.obj (puncturedPair ℝ (n + 1)).snd) _⦋n⦌ :=
  ((puncturedPair ℝ (n + 1)).snd.toSSetObjEquiv _).symm
    (standardFaceMap n i)

/-- 设 `R` 为交换环，`d` 为自然数。这里给出商奇异链
复形 `C_*(ℝ^d; R)/C_*(ℝ^d \ {0}; R)`，对应的空间对由实坐标空间和它的
去心子空间组成。 -/
abbrev standardLocalRelativeChainComplex (d : ℕ) :=
  (_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainFunctor R).obj (puncturedPair ℝ d)

/-- 设 `R` 为交换环，`d` 为自然数。这里给出链复形的商映射
`C_*(ℝ^d; R) → C_*(ℝ^d, ℝ^d \ {0}; R)`，它将包含在去心空间中
的链置为零。 -/
def standardLocalProjection (d : ℕ) :
    ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.chainPairFunctor R).obj (puncturedPair ℝ d)).right ⟶
      standardLocalRelativeChainComplex R d :=
  _root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainProjection R (puncturedPair ℝ d)

/-- 设 `R` 为交换环，`d` 为自然数。`ℝ^d` 中选定的仿射单纯形的
有序顶点为 `e₀, …, e_{d-1}, (-1, …, -1)`，其中 `e_j` 为标准基向量。这个
线性映射 `R → C_d(ℝ^d; R)` 将 `r` 映到该奇异单纯形的 `r` 倍。 -/
def standardAmbientSimplexChain (d : ℕ) :
    ModuleCat.of R R ⟶
      ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.chainPairFunctor R).obj (puncturedPair ℝ d)).right.X d :=
  (TopCat.toSSet.obj (puncturedPair ℝ d).fst).ιChainComplex
    (standardSingularSimplex d)

/-- 设 `R` 为交换环，`d` 为自然数。`ℝ^d` 中选定的仿射单纯形的
有序顶点为 `e₀, …, e_{d-1}, (-1, …, -1)`，其中 `e_j` 为标准基向量。这个
映射 `R → C_d(ℝ^d, ℝ^d \ {0}; R)` 将 `1` 映到该单纯形的相对链类，
即模去去心空间中的链后所得的类。 -/
def standardLocalChain (d : ℕ) :
    ModuleCat.of R R ⟶ (standardLocalRelativeChainComplex R d).X d :=
  standardAmbientSimplexChain R d ≫ (standardLocalProjection R d).f d

/-- 设 `R` 为交换环，`n` 为自然数，`i` 为面指标。这个线性映射 `R →
C_n(ℝ^{n+1}; R)` 将 `1` 映到仿射单纯形的第 `i` 个面，该单纯形的有序顶点依次为
各标准基向量和 `(-1, …, -1)`。 -/
def standardAmbientFaceChain (n : ℕ) (i : Fin (n + 2)) :
    ModuleCat.of R R ⟶
      ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.chainPairFunctor R).obj (puncturedPair ℝ (n + 1))).right.X n :=
  (TopCat.toSSet.obj (puncturedPair ℝ (n + 1)).fst).ιChainComplex
    ((TopCat.toSSet.obj (puncturedPair ℝ (n + 1)).fst).δ i
      (standardSingularSimplex (n + 1)))

/-- 设 `R` 为交换环，`n` 为自然数，`i` 为面指标。这个映射 `R →
C_n(ℝ^{n+1} \ {0}; R)` 将 `1` 映到仿射单纯形的第 `i` 个面，该单纯形的顶点依次为
各标准基向量和 `(-1, …, -1)`。每个这样的面都避开原点。 -/
def standardSubspaceFaceChain (n : ℕ) (i : Fin (n + 2)) :
    ModuleCat.of R R ⟶
      ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.chainPairFunctor R).obj (puncturedPair ℝ (n + 1))).left.X n :=
  (TopCat.toSSet.obj (puncturedPair ℝ (n + 1)).snd).ιChainComplex
    (standardFaceSimplex n i)

lemma standardFaceChain_inclusion (n : ℕ) (i : Fin (n + 2)) :
    standardSubspaceFaceChain R n i ≫
      ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.chainPairFunctor R).obj (puncturedPair ℝ (n + 1))).hom.f n =
    standardAmbientFaceChain R n i := by
  change (TopCat.toSSet.obj (puncturedPair ℝ (n + 1)).snd).ιChainComplex
      (standardFaceSimplex n i) ≫
    (SSet.chainComplexMap
      (TopCat.toSSet.map (puncturedPair ℝ (n + 1)).map)
      (ModuleCat.of R R)).f n = _
  rw [SSet.ι_chainComplexMap_f]
  rfl

lemma standardAmbientSimplexChain_boundary (n : ℕ) :
    standardAmbientSimplexChain R (n + 1) ≫
      ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.chainPairFunctor R).obj (puncturedPair ℝ (n + 1))).right.d (n + 1) n =
    ∑ i : Fin (n + 2), (-1) ^ i.val • standardAmbientFaceChain R n i :=
  SSet.ιChainComplex_d
    (TopCat.toSSet.obj (puncturedPair ℝ (n + 1)).fst)
    (ModuleCat.of R R) (standardSingularSimplex (n + 1))

lemma standardAmbientFaceChain_projection (n : ℕ) (i : Fin (n + 2)) :
    standardAmbientFaceChain R n i ≫ (standardLocalProjection R (n + 1)).f n = 0 := by
  rw [← standardFaceChain_inclusion, Category.assoc, ← HomologicalComplex.comp_f,
    standardLocalProjection, _root_.OAI.AlgebraicTopology.Singular.CohomologyTo.subspaceChainMap_relativeChainProjection,
    HomologicalComplex.zero_f, comp_zero]

lemma standardLocalChain_boundary_succ (n : ℕ) :
    standardLocalChain R (n + 1) ≫
      (standardLocalRelativeChainComplex R (n + 1)).d (n + 1) n = 0 := by
  rw [standardLocalChain, Category.assoc, (standardLocalProjection R (n + 1)).comm (n + 1) n,
    ← Category.assoc, standardAmbientSimplexChain_boundary, Preadditive.sum_comp]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Preadditive.zsmul_comp, standardAmbientFaceChain_projection, smul_zero]

lemma standardLocalChain_boundary (d : ℕ) :
    standardLocalChain R d ≫
      (standardLocalRelativeChainComplex R d).d d ((ComplexShape.down ℕ).next d) = 0 := by
  cases d with
  | zero => simp
  | succ n => rw [ChainComplex.next_nat_succ]; exact standardLocalChain_boundary_succ R n

/-- 设 `R` 为交换环，`d` 为自然数。`ℝ^d` 中选定的仿射单纯形的
有序顶点为 `e₀, …, e_{d-1}, (-1, …, -1)`，其中 `e_j` 为标准基向量。它的
边界包含在 `ℝ^d \ {0}` 中，因此该单纯形定义了一个相对循环。这个从 `R` 到相对
循环群的映射把 `1` 映到该循环。 -/
def standardLocalCycle (d : ℕ) :
    ModuleCat.of R R ⟶ (standardLocalRelativeChainComplex R d).cycles d :=
  (standardLocalRelativeChainComplex R d).liftCycles (standardLocalChain R d)
    ((ComplexShape.down ℕ).next d) rfl (standardLocalChain_boundary R d)

/-- 设 `R` 为交换环，`d` 为自然数。`ℝ^d` 中选定的仿射单纯形的
有序顶点为 `e₀, …, e_{d-1}, (-1, …, -1)`，其中 `e_j` 为标准基向量。这里给出
它在 `H_d(ℝ^d, ℝ^d \ {0}; R)` 中系数为 `1` 的类。由于所有面都避开原点，
它的边界在相对链群中为零。 -/
def standardLocalClass (d : ℕ) : _root_.OAI.AlgebraicTopology.Singular.Cohomology.RelativeHomology R (puncturedPair ℝ d) d :=
  ((standardLocalCycle R d ≫ (standardLocalRelativeChainComplex R d).homologyπ d).hom) 1

end Singular
end

end

end OAI.AlgebraicTopology.LocalHomology.FundamentalClass
