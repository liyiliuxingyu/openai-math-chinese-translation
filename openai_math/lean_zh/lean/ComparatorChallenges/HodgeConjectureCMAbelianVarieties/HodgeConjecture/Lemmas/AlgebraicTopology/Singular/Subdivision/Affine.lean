/-
Copyright 2026 Paul Lezeau and The Formal Conjectures Authors.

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
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Subdivision.BarycentricAllDegrees
import HodgeConjecture.Mathlib.Geometry.Convex.StdSimplexMetric
import Mathlib.Geometry.Convex.ConvexSpace.Barycenter

import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Subdivision.BarycentricOuterFaces
import Mathlib.Logic.Equiv.PartialEquiv

namespace OAI.AlgebraicTopology.Singular.SubdivisionAffine

open scoped OAI.Geometry.Foundations.ConvexStdSimplexMetric.Convexity.StdSimplex

/-!
本模块移植自 Paul Lezeau 在
`sphere-six-complex` 的拉取请求 #49 中的相应文件，遵循 Apache-2.0 许可证。

# 将重心旗仿射实现为奇异单纯形

重心细分的神经模型中的一个单纯形是由非空面组成的旗。
本文件将这种旗映到以这些面的重心为顶点的
仿射奇异单纯形。这里特意按次数逐一构造，因为余维一的面公式
正是将组合细分链的边界计算转移到
通常奇异链上所需的结果。
-/

section

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits PartialOrder Simplicial

open scoped _root_.OAI.Geometry.Foundations.ConvexStdSimplexMetric.Convexity.StdSimplex

section
section

/-- 标准单纯形中有限个点的仿射组合。 -/
noncomputable def stdSimplexAffineCombination
    {X Y : Type*} [Fintype X] [Fintype Y]
    (p : X → Convexity.StdSimplex ℝ Y) (w : Convexity.StdSimplex ℝ X) :
    Convexity.StdSimplex ℝ Y :=
  _root_.OAI.Geometry.Foundations.ConvexStdSimplexMetric.Convexity.StdSimplex.ofCoordinates (fun y ↦ ∑ x, w x * p x y)
    (fun y ↦ Finset.sum_nonneg (fun x _ ↦ mul_nonneg
      (Convexity.StdSimplex.weights_nonneg (w := w) x)
      (Convexity.StdSimplex.weights_nonneg (w := p x) y)))
    (by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, Convexity.StdSimplex.total_of_fintype, mul_one])

@[simp]
theorem stdSimplexAffineCombination_apply
    {X Y : Type*} [Fintype X] [Fintype Y]
    (p : X → Convexity.StdSimplex ℝ Y) (w : Convexity.StdSimplex ℝ X) (y : Y) :
    stdSimplexAffineCombination p w y = ∑ x, w x * p x y := by
  exact _root_.OAI.Geometry.Foundations.ConvexStdSimplexMetric.Convexity.StdSimplex.ofCoordinates_weights _ _ _ _

/-- 仿射组合随系数单纯形中的点连续变化。 -/
theorem continuous_stdSimplexAffineCombination
    {X Y : Type*} [Fintype X] [Fintype Y]
    (p : X → Convexity.StdSimplex ℝ Y) :
    Continuous (stdSimplexAffineCombination p) := by
  apply (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ Y).continuous_iff.mpr
  change Continuous (fun (w : Convexity.StdSimplex ℝ X) (y : Y) ↦
    stdSimplexAffineCombination p w y)
  simp_rw [stdSimplexAffineCombination_apply]
  apply continuous_pi
  intro y
  exact continuous_finsetSum _ fun x _ ↦
    (Convexity.StdSimplex.continuous_weights_apply ℝ x).mul continuous_const

/-- 对系数重新编号即对应于对仿射单纯形的顶点重新编号。 -/
theorem stdSimplexAffineCombination_map
    {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (f : X → Y) (p : Y → Convexity.StdSimplex ℝ Z) (w : Convexity.StdSimplex ℝ X) :
    stdSimplexAffineCombination p (Convexity.StdSimplex.map f w) =
      stdSimplexAffineCombination (p ∘ f) w := by
  classical
  ext z
  simp only [stdSimplexAffineCombination_apply, _root_.OAI.Geometry.Foundations.ConvexStdSimplexMetric.Convexity.StdSimplex.weights_map_sum, Function.comp_apply, Finset.sum_mul]
  calc
    ∑ y, ∑ x with f x = y, w x * p y z =
        ∑ y, ∑ x with f x = y, w x * p (f x) z := by
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro x hx
      rw [(Finset.mem_filter.mp hx).2]
    _ = ∑ x, w x * p (f x) z :=
      Finset.sum_fiberwise Finset.univ f (fun x ↦ w x * p (f x) z)

/-- 用单射重新编号时，其像中每个点对应的系数保持不变。 -/
@[simp]
theorem stdSimplex_map_apply_injective
    {X Y : Type*} [Fintype X] [Fintype Y]
    (f : X → Y) (hf : Function.Injective f)
    (w : Convexity.StdSimplex ℝ X) (x : X) :
    Convexity.StdSimplex.map f w (f x) = w x := by
  classical
  simp only [_root_.OAI.Geometry.Foundations.ConvexStdSimplexMetric.Convexity.StdSimplex.weights_map_sum, hf.eq_iff]
  have hfilter : Finset.univ.filter (fun a : X ↦ a = x) = {x} := by
    ext a
    simp [eq_comm]
  rw [hfilter]
  simp

/-- 用单射重新编号后，其像之外各点对应的系数均为零。 -/
theorem stdSimplex_map_apply_eq_zero_of_not_mem_range
    {X Y : Type*} [Fintype X] [Fintype Y]
    (f : X → Y) (w : Convexity.StdSimplex ℝ X) (y : Y)
    (hy : y ∉ Set.range f) :
    Convexity.StdSimplex.map f w y = 0 := by
  classical
  simp only [_root_.OAI.Geometry.Foundations.ConvexStdSimplexMetric.Convexity.StdSimplex.weights_map_sum]
  apply Finset.sum_eq_zero
  intro x hx
  exact (hy ⟨x, (Finset.mem_filter.mp hx).2⟩).elim

/-- 标准单纯形上的映射与取有限仿射组合可交换。 -/
theorem stdSimplex_map_affineCombination
    {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (f : Y → Z) (p : X → Convexity.StdSimplex ℝ Y) (w : Convexity.StdSimplex ℝ X) :
    Convexity.StdSimplex.map f (stdSimplexAffineCombination p w) =
      stdSimplexAffineCombination (fun x ↦ Convexity.StdSimplex.map f (p x)) w := by
  classical
  ext z
  simp only [_root_.OAI.Geometry.Foundations.ConvexStdSimplexMetric.Convexity.StdSimplex.weights_map_sum,
    stdSimplexAffineCombination_apply]
  change (Finset.univ.filter (fun y ↦ f y = z)).sum
      (fun y ↦ ∑ x, w x * p x y) =
    ∑ x, w x * (Finset.univ.filter (fun y ↦ f y = z)).sum (fun y ↦ p x y)
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]

/-- 标准 `n` 单纯形的非空面的重心，视为环境标准
单纯形中的点。 -/
noncomputable def nonemptyFiniteChainBarycenter {n : ℕ}
    (A : NonemptyFiniteChains (ULift.{0} (Fin (n + 1)))) :
    Convexity.StdSimplex ℝ (Fin (n + 1)) := by
  haveI : Nonempty A.finset := A.nonempty.to_subtype
  exact Convexity.StdSimplex.map (fun a : A.finset ↦ a.1.down)
    (Convexity.StdSimplex.barycenter : Convexity.StdSimplex ℝ A.finset)

/-- 面的重心的坐标公式。 -/
@[simp]
theorem nonemptyFiniteChainBarycenter_apply {n : ℕ}
    (A : NonemptyFiniteChains (ULift.{0} (Fin (n + 1))))
    (i : Fin (n + 1)) :
    nonemptyFiniteChainBarycenter A i =
      if ULift.up i ∈ A.finset then (A.finset.card : ℝ)⁻¹ else 0 := by
  classical
  let : Nonempty A.finset := A.nonempty.to_subtype
  unfold nonemptyFiniteChainBarycenter
  simp only [_root_.OAI.Geometry.Foundations.ConvexStdSimplexMetric.Convexity.StdSimplex.weights_map_sum]
  by_cases hi : ULift.up i ∈ A.finset
  · rw [ite_eq_left hi]
    have hfilter :
        Finset.univ.filter (fun a : A.finset ↦ a.1.down = i) =
          {(⟨ULift.up i, hi⟩ : A.finset)} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · exact fun ha ↦ Subtype.ext (ULift.ext _ _ ha)
      · rintro rfl
        rfl
    rw [hfilter]
    simp only [Finset.sum_singleton]
    change (Convexity.StdSimplex.barycenter : Convexity.StdSimplex ℝ A.finset).weights _ = _
    rw [Convexity.StdSimplex.weights_barycenter_apply, Fintype.card_coe]
  · rw [ite_eq_right hi]
    have hfilter :
        Finset.univ.filter (fun a : A.finset ↦ a.1.down = i) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro a _ ha
      apply hi
      have haup : a.1 = ULift.up i := ULift.ext _ _ ha
      simpa [haup] using a.2
    rw [hfilter]
    simp

/-- 与标准单纯形的面包含映射对应的顶点序嵌入。 -/
def standardSimplexFaceVertexOrderHom
    (n : ℕ) (p : Fin (n + 2)) :
    ULift.{0} (Fin (n + 1)) →o ULift.{0} (Fin (n + 2)) where
  toFun a := ULift.up (p.succAbove a.down)
  monotone' _ _ h := (Fin.strictMono_succAbove p).monotone h

/-- 显式给出的面顶点嵌入就是 `SimplexCategory.sd` 所用的顶点映射。 -/
theorem standardSimplexFaceVertexOrderHom_eq_toPartOrd
    (n : ℕ) (p : Fin (n + 2)) :
    standardSimplexFaceVertexOrderHom n p =
      (SimplexCategory.toPartOrd.{0}.map (SimplexCategory.δ p)).hom := by
  ext a
  induction a
  rfl

/-- 面的包含映射将各面的重心映到环境单纯形中相应面的重心。 -/
theorem nonemptyFiniteChainBarycenter_face
    (n : ℕ) (p : Fin (n + 2))
    (A : NonemptyFiniteChains (ULift.{0} (Fin (n + 1)))) :
    nonemptyFiniteChainBarycenter
        (A.map (standardSimplexFaceVertexOrderHom n p)) =
      Convexity.StdSimplex.map p.succAbove (nonemptyFiniteChainBarycenter A) := by
  classical
  let g := standardSimplexFaceVertexOrderHom n p
  change nonemptyFiniteChainBarycenter (A.map g) =
    Convexity.StdSimplex.map p.succAbove (nonemptyFiniteChainBarycenter A)
  have hg (a : ULift.{0} (Fin (n + 1))) :
      g a = ULift.up (p.succAbove a.down) := by
    induction a
    rfl
  have hginj : Function.Injective g := by
    intro a b hab
    rw [hg a, hg b] at hab
    exact ULift.down_injective (Fin.succAbove_right_injective (congrArg ULift.down hab))
  have hcard : (A.map g).finset.card = A.finset.card := by
    let : DecidableEq (ULift.{0} (Fin (n + 2))) := Classical.decEq _
    unfold NonemptyFiniteChains.map
    exact Finset.card_image_of_injective A.finset hginj
  ext y
  by_cases hy : y ∈ Set.range p.succAbove
  · obtain ⟨x, rfl⟩ := hy
    have hmem :
        ULift.up (p.succAbove x) ∈ (A.map g).finset ↔
          ULift.up x ∈ A.finset := by
      rw [NonemptyFiniteChains.mem_map_iff]
      constructor
      · rintro ⟨a, ha, hga⟩
        rw [hg a] at hga
        have haeq : a = ULift.up x := ULift.ext _ _
          (Fin.succAbove_right_injective (ULift.up_injective hga))
        simpa [haeq] using ha
      · intro hx
        exact ⟨ULift.up x, hx, by simp [hg]⟩
    rw [stdSimplex_map_apply_injective p.succAbove Fin.succAbove_right_injective,
      nonemptyFiniteChainBarycenter_apply, nonemptyFiniteChainBarycenter_apply]
    by_cases hx : ULift.up x ∈ A.finset
    · simp [hx, hmem.mpr hx, hcard]
    · have hx' : ULift.up (p.succAbove x) ∉ (A.map g).finset :=
        fun h ↦ hx (hmem.mp h)
      simp [hx, hx']
  · rw [stdSimplex_map_apply_eq_zero_of_not_mem_range p.succAbove _ y hy,
      nonemptyFiniteChainBarycenter_apply, ite_eq_right]
    intro hmem
    rw [NonemptyFiniteChains.mem_map_iff] at hmem
    obtain ⟨a, _, hga⟩ := hmem
    rw [hg a] at hga
    exact hy ⟨a.down, ULift.up_injective hga⟩

/-- 与非空面构成的旗相对应的仿射映射。 -/
noncomputable def affineFlagContinuousMap (n k : ℕ)
    (F : ComposableArrows
      (NonemptyFiniteChains (ULift.{0} (Fin (n + 1)))) k) :
    C(Convexity.StdSimplex ℝ (Fin (k + 1)), Convexity.StdSimplex ℝ (Fin (n + 1))) :=
  ⟨stdSimplexAffineCombination
      (fun j ↦ nonemptyFiniteChainBarycenter (F.obj j)),
    continuous_stdSimplexAffineCombination _⟩

/-- 标准单纯形的余维一面的连续仿射包含映射。 -/
noncomputable def standardSimplexFaceContinuousMap
    (n : ℕ) (p : Fin (n + 2)) :
    C(Convexity.StdSimplex ℝ (Fin (n + 1)), Convexity.StdSimplex ℝ (Fin (n + 2))) :=
  ⟨Convexity.StdSimplex.map p.succAbove, Convexity.StdSimplex.continuous_map ℝ p.succAbove⟩

/-- 旗的仿射实现关于环境单纯形的余面包含映射具有自然性。 -/
theorem affineFlagContinuousMap_face
    (n k : ℕ) (p : Fin (n + 2))
    (F : (SimplexCategory.sd.{0}.obj (SimplexCategory.mk n)).obj
      (Opposite.op (SimplexCategory.mk k))) :
    affineFlagContinuousMap (n + 1) k
        ((SimplexCategory.sd.{0}.map (SimplexCategory.δ p)).app _ F) =
      (standardSimplexFaceContinuousMap n p).comp
        (affineFlagContinuousMap n k F) := by
  apply ContinuousMap.ext
  intro w
  change stdSimplexAffineCombination
      (fun j ↦ nonemptyFiniteChainBarycenter
        (((SimplexCategory.sd.{0}.map (SimplexCategory.δ p)).app _ F).obj j)) w =
    Convexity.StdSimplex.map p.succAbove
      (stdSimplexAffineCombination
        (fun j ↦ nonemptyFiniteChainBarycenter (F.obj j)) w)
  rw [stdSimplex_map_affineCombination]
  apply congrArg (fun q ↦ stdSimplexAffineCombination q w)
  funext j
  change nonemptyFiniteChainBarycenter
      ((F.obj j).map
        (SimplexCategory.toPartOrd.{0}.map (SimplexCategory.δ p)).hom) = _
  rw [← standardSimplexFaceVertexOrderHom_eq_toPartOrd]
  exact nonemptyFiniteChainBarycenter_face n p (F.obj j)

/-- 将面的包含映射视为拓扑空间的态射。 -/
noncomputable def standardSimplexFaceTopCatMap
    (n : ℕ) (p : Fin (n + 2)) :
    TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 1))) ⟶
      TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 2))) :=
  TopCat.ofHom (standardSimplexFaceContinuousMap n p)

/-- 将重心细分的神经中的一个旗视为环境拓扑标准单纯形的
一个通常奇异单纯形。 -/
noncomputable def affineFlagSingularSimplex (n k : ℕ)
    (F : (SimplexCategory.sd.{0}.obj (SimplexCategory.mk n)).obj
      (Opposite.op (SimplexCategory.mk k))) :
    (TopCat.toSSet.obj (TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 1))))).obj
      (Opposite.op (SimplexCategory.mk k)) :=
  (TopCat.toSSetObjEquiv _ _).symm (affineFlagContinuousMap n k F)

/-- 将奇异单纯形描述为连续映射时，它关于
拓扑空间的函子性由后复合给出。 -/
@[simp]
theorem toSSetObjEquiv_map_apply
    {X Y : TopCat.{0}} (f : X ⟶ Y) {k : ℕ}
    (x : (TopCat.toSSet.obj X).obj
      (Opposite.op (SimplexCategory.mk k)))
    (w : Convexity.StdSimplex ℝ (Fin (k + 1))) :
    Y.toSSetObjEquiv _ ((TopCat.toSSet.map f).app _ x) w =
      f (X.toSSetObjEquiv _ x w) :=
  rfl

/-- 由旗得到的仿射奇异单纯形与环境单纯形的余面包含映射可交换。 -/
theorem affineFlagSingularSimplex_face
    (n k : ℕ) (p : Fin (n + 2))
    (F : (SimplexCategory.sd.{0}.obj (SimplexCategory.mk n)).obj
      (Opposite.op (SimplexCategory.mk k))) :
    (TopCat.toSSet.map (standardSimplexFaceTopCatMap n p)).app _
        (affineFlagSingularSimplex n k F) =
      affineFlagSingularSimplex (n + 1) k
        ((SimplexCategory.sd.{0}.map (SimplexCategory.δ p)).app _ F) := by
  apply (TopCat.toSSetObjEquiv _ _).injective
  apply ContinuousMap.ext
  intro w
  rw [toSSetObjEquiv_map_apply]
  change standardSimplexFaceContinuousMap n p
      (affineFlagContinuousMap n k F w) =
    affineFlagContinuousMap (n + 1) k
      ((SimplexCategory.sd.{0}.map (SimplexCategory.δ p)).app _ F) w
  rw [affineFlagContinuousMap_face]
  rfl

/-- 删除旗的一个顶点等同于将其仿射奇异单纯形限制到
相应的面上。 -/
@[simp]
theorem affineFlagSingularSimplex_delta
    (n k : ℕ) (i : Fin (k + 2))
    (F : (SimplexCategory.sd.{0}.obj (SimplexCategory.mk n)).obj
      (Opposite.op (SimplexCategory.mk (k + 1)))) :
    (TopCat.toSSet.obj (TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 1))))).δ i
        (affineFlagSingularSimplex n (k + 1) F) =
      affineFlagSingularSimplex n k
        ((SimplexCategory.sd.{0}.obj (SimplexCategory.mk n)).δ i F) := by
  apply (TopCat.toSSetObjEquiv _ _).injective
  apply ContinuousMap.ext
  intro w
  change stdSimplexAffineCombination
      (fun j ↦ nonemptyFiniteChainBarycenter (F.obj j))
        (Convexity.StdSimplex.map i.succAbove w) =
    stdSimplexAffineCombination
      (fun j ↦ nonemptyFiniteChainBarycenter
        (((SimplexCategory.sd.{0}.obj (SimplexCategory.mk n)).δ i F).obj j)) w
  rw [stdSimplexAffineCombination_map]
  rfl

/-- 将每个旗实现为其仿射奇异单纯形的 `k` 次同态。 -/
noncomputable def affineFlagChainComponent (n k : ℕ) :
    ((SimplexCategory.sd.{0}.obj (SimplexCategory.mk n)).chainComplex
        (AddCommGrpCat.of ℤ)).X k ⟶
      ((TopCat.toSSet.obj (TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 1))))).chainComplex
        (AddCommGrpCat.of ℤ)).X k :=
  Sigma.desc (fun F ↦
    (TopCat.toSSet.obj (TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 1))))).ιChainComplex
      (affineFlagSingularSimplex n k F))

@[reassoc (attr := simp)]
theorem iota_affineFlagChainComponent
    (n k : ℕ)
    (F : (SimplexCategory.sd.{0}.obj (SimplexCategory.mk n)).obj
      (Opposite.op (SimplexCategory.mk k))) :
    (SimplexCategory.sd.{0}.obj (SimplexCategory.mk n)).ιChainComplex F ≫
        affineFlagChainComponent n k =
      (TopCat.toSSet.obj (TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 1))))).ιChainComplex
        (affineFlagSingularSimplex n k F) := by
  apply Sigma.ι_comp_desc

/-- 旗的仿射实现与单纯微分可交换。 -/
theorem affineFlagChainComponents_commute (n k : ℕ) :
    affineFlagChainComponent n (k + 1) ≫
        ((TopCat.toSSet.obj
          (TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 1))))).chainComplex
            (AddCommGrpCat.of ℤ)).d (k + 1) k =
      ((SimplexCategory.sd.{0}.obj (SimplexCategory.mk n)).chainComplex
          (AddCommGrpCat.of ℤ)).d (k + 1) k ≫
        affineFlagChainComponent n k := by
  apply (SimplexCategory.sd.{0}.obj
    (SimplexCategory.mk n)).chainComplex_hom_ext
  intro F
  rw [← Category.assoc, iota_affineFlagChainComponent, SSet.ιChainComplex_d,
    ← Category.assoc, SSet.ιChainComplex_d, Preadditive.sum_comp]
  simp only [Preadditive.zsmul_comp, iota_affineFlagChainComponent,
    affineFlagSingularSimplex_delta]

/-- 从重心细分的神经模型到拓扑标准单纯形的通常奇异
链复形的各次仿射实现。 -/
noncomputable def affineFlagChainMap (n : ℕ) :
    (SimplexCategory.sd.{0}.obj (SimplexCategory.mk n)).chainComplex
        (AddCommGrpCat.of ℤ) ⟶
      (TopCat.toSSet.obj (TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 1))))).chainComplex
        (AddCommGrpCat.of ℤ) :=
  ChainComplex.ofHom (affineFlagChainComponent n)
    (affineFlagChainComponents_commute n)

@[simp]
theorem affineFlagChainMap_f (n k : ℕ) :
    (affineFlagChainMap n).f k = affineFlagChainComponent n k :=
  rfl

/-- 旗的仿射链映射与环境单纯形的余面包含映射可交换。 -/
theorem affineFlagChainMap_face
    (n : ℕ) (p : Fin (n + 2)) :
    affineFlagChainMap n ≫
        SSet.chainComplexMap
          (TopCat.toSSet.map (standardSimplexFaceTopCatMap n p))
          (AddCommGrpCat.of ℤ) =
      SSet.chainComplexMap
          (SimplexCategory.sd.{0}.map (SimplexCategory.δ p))
          (AddCommGrpCat.of ℤ) ≫
        affineFlagChainMap (n + 1) := by
  apply HomologicalComplex.Hom.ext
  funext k
  apply (SimplexCategory.sd.{0}.obj
    (SimplexCategory.mk n)).chainComplex_hom_ext
  intro F
  change ((SimplexCategory.sd.{0}.obj
      (SimplexCategory.mk n)).ιChainComplex F ≫
        (affineFlagChainMap n).f k) ≫
      (SSet.chainComplexMap
        (TopCat.toSSet.map (standardSimplexFaceTopCatMap n p))
        (AddCommGrpCat.of ℤ)).f k =
    ((SimplexCategory.sd.{0}.obj
      (SimplexCategory.mk n)).ιChainComplex F ≫
        (SSet.chainComplexMap
          (SimplexCategory.sd.{0}.map (SimplexCategory.δ p))
          (AddCommGrpCat.of ℤ)).f k) ≫
      (affineFlagChainMap (n + 1)).f k
  simp only [affineFlagChainMap_f]
  rw [iota_affineFlagChainComponent, SSet.ι_chainComplexMap_f,
    affineFlagSingularSimplex_face, SSet.ι_chainComplexMap_f,
    iota_affineFlagChainComponent]

/-- 拓扑标准 `n` 单纯形的带符号仿射重心细分，这里视为
一条整系数奇异链。 -/
noncomputable def affineSubdividedSimplexFundamentalChain (n : ℕ) :
    AddCommGrpCat.of ℤ ⟶
      ((TopCat.toSSet.obj (TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 1))))).chainComplex
        (AddCommGrpCat.of ℤ)).X n :=
  _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.subdividedSimplexFundamentalChain n ≫ (affineFlagChainMap n).f n

/-- 在环境单纯形中实现一个已经细分的面，等同于先实现该面，
再应用拓扑余面包含映射。 -/
theorem affineSubdividedSimplexFundamentalChain_face
    (n : ℕ) (p : Fin (n + 2)) :
    affineSubdividedSimplexFundamentalChain n ≫
        (SSet.chainComplexMap
          (TopCat.toSSet.map (standardSimplexFaceTopCatMap n p))
          (AddCommGrpCat.of ℤ)).f n =
      (_root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.subdividedSimplexFundamentalChain n ≫
        (SSet.chainComplexMap
          (SimplexCategory.sd.{0}.map (SimplexCategory.δ p))
          (AddCommGrpCat.of ℤ)).f n) ≫
        (affineFlagChainMap (n + 1)).f n := by
  have h := congrArg (fun F ↦ F.f n) (affineFlagChainMap_face n p)
  change (affineFlagChainMap n).f n ≫
      (SSet.chainComplexMap
        (TopCat.toSSet.map (standardSimplexFaceTopCatMap n p))
        (AddCommGrpCat.of ℤ)).f n =
    (SSet.chainComplexMap
      (SimplexCategory.sd.{0}.map (SimplexCategory.δ p))
      (AddCommGrpCat.of ℤ)).f n ≫
      (affineFlagChainMap (n + 1)).f n at h
  rw [affineSubdividedSimplexFundamentalChain, Category.assoc, h, ← Category.assoc]

/-- 实现后的交错边界链，其中每个细分面的旗都在
环境拓扑 `(n+1)` 单纯形中解释。 -/
noncomputable def affineSubdividedSimplexAlternatingFaceChain (n : ℕ) :
    AddCommGrpCat.of ℤ ⟶
      ((TopCat.toSSet.obj (TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 2))))).chainComplex
        (AddCommGrpCat.of ℤ)).X n :=
  _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.subdividedSimplexAlternatingFaceChain n ≫ (affineFlagChainMap (n + 1)).f n

/-- 仿射细分后的各面的交错和，其中每个面都嵌入环境
拓扑标准单纯形中。 -/
noncomputable def affineSubdividedSimplexExpectedBoundaryChain (n : ℕ) :
    AddCommGrpCat.of ℤ ⟶
      ((TopCat.toSSet.obj (TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 2))))).chainComplex
        (AddCommGrpCat.of ℤ)).X n :=
  ∑ p : Fin (n + 2), (-1 : ℤ) ^ p.val •
    (affineSubdividedSimplexFundamentalChain n ≫
      (SSet.chainComplexMap
        (TopCat.toSSet.map (standardSimplexFaceTopCatMap n p))
        (AddCommGrpCat.of ℤ)).f n)

/-- 模型中的交错面链经实现后得到几何上的交错面链。 -/
theorem affineSubdividedSimplexAlternatingFaceChain_eq_expected
    (n : ℕ) :
    affineSubdividedSimplexAlternatingFaceChain n =
      affineSubdividedSimplexExpectedBoundaryChain n := by
  rw [affineSubdividedSimplexAlternatingFaceChain, _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.subdividedSimplexAlternatingFaceChain,
    Preadditive.sum_comp, affineSubdividedSimplexExpectedBoundaryChain]
  apply Finset.sum_congr rfl
  intro p _
  simp only [Preadditive.zsmul_comp, Category.assoc]
  apply congrArg (fun f ↦ ((-1 : ℤ) ^ p.val) • f)
  exact (affineSubdividedSimplexFundamentalChain_face n p).symm

/-- 在通常奇异链复形中，仿射重心细分的基本链具有预期的
交错边界。 -/
theorem affineSubdividedSimplexFundamentalChain_boundary (n : ℕ) :
    affineSubdividedSimplexFundamentalChain (n + 1) ≫
        ((TopCat.toSSet.obj
          (TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 2))))).chainComplex
            (AddCommGrpCat.of ℤ)).d (n + 1) n =
      affineSubdividedSimplexAlternatingFaceChain n := by
  let F := affineFlagChainMap (n + 1)
  change (_root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.subdividedSimplexFundamentalChain (n + 1) ≫ F.f (n + 1)) ≫ _ = _
  calc
    _ = _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.subdividedSimplexFundamentalChain (n + 1) ≫
        (F.f (n + 1) ≫ _) := Category.assoc _ _ _
    _ = _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.subdividedSimplexFundamentalChain (n + 1) ≫
        (_ ≫ F.f n) := by rw [F.comm]
    _ = (_root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.subdividedSimplexFundamentalChain (n + 1) ≫
        ((SimplexCategory.sd.{0}.obj (SimplexCategory.mk (n + 1))).chainComplex
          (AddCommGrpCat.of ℤ)).d (n + 1) n) ≫ F.f n :=
      (Category.assoc _ _ _).symm
    _ = _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.subdividedSimplexAlternatingFaceChain n ≫ F.f n := by
      rw [_root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricOuterFaces.barycentricFundamentalBoundaryIdentity n]
    _ = _ := rfl

/-- 仿射细分边界定理的几何形式。 -/
theorem affineSubdividedSimplexFundamentalChain_boundary_expected
    (n : ℕ) :
    affineSubdividedSimplexFundamentalChain (n + 1) ≫
        ((TopCat.toSSet.obj
          (TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 2))))).chainComplex
            (AddCommGrpCat.of ℤ)).d (n + 1) n =
      affineSubdividedSimplexExpectedBoundaryChain n := by
  rw [affineSubdividedSimplexFundamentalChain_boundary,
    affineSubdividedSimplexAlternatingFaceChain_eq_expected]

/-- 奇异单纯形所表示的拓扑映射。 -/
noncomputable def singularSimplexTopCatMap
    (X : TopCat.{0}) (n : ℕ)
    (x : (TopCat.toSSet.obj X).obj
      (Opposite.op (SimplexCategory.mk n))) :
    TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 1))) ⟶ X :=
  TopCat.ofHom (X.toSSetObjEquiv _ x)

/-- 奇异单纯形的一个面所表示的映射由原映射与
标准拓扑余面包含映射作前复合得到。 -/
theorem singularSimplexTopCatMap_delta
    (X : TopCat.{0}) (n : ℕ)
    (x : (TopCat.toSSet.obj X).obj
      (Opposite.op (SimplexCategory.mk (n + 1))))
    (p : Fin (n + 2)) :
    standardSimplexFaceTopCatMap n p ≫
        singularSimplexTopCatMap X (n + 1) x =
      singularSimplexTopCatMap X n ((TopCat.toSSet.obj X).δ p x) := by
  ext w
  rfl

/-- 映射一个奇异单纯形，等同于对它所表示的拓扑映射作后复合。 -/
theorem singularSimplexTopCatMap_map
    {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ)
    (x : (TopCat.toSSet.obj X).obj
      (Opposite.op (SimplexCategory.mk n))) :
    singularSimplexTopCatMap Y n ((TopCat.toSSet.map f).app _ x) =
      singularSimplexTopCatMap X n x ≫ f := by
  ext w
  rfl

/-- 与单个奇异单纯形对应的仿射重心细分链。 -/
noncomputable def affineSubdivisionSingularSimplexChain
    (X : TopCat.{0}) (n : ℕ)
    (x : (TopCat.toSSet.obj X).obj
      (Opposite.op (SimplexCategory.mk n))) :
    AddCommGrpCat.of ℤ ⟶
      ((TopCat.toSSet.obj X).chainComplex (AddCommGrpCat.of ℤ)).X n :=
  affineSubdividedSimplexFundamentalChain n ≫
    (SSet.chainComplexMap
      (TopCat.toSSet.map (singularSimplexTopCatMap X n x))
      (AddCommGrpCat.of ℤ)).f n

/-- 单个奇异单纯形的细分关于目标空间具有自然性。 -/
theorem affineSubdivisionSingularSimplexChain_naturality
    {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ)
    (x : (TopCat.toSSet.obj X).obj
      (Opposite.op (SimplexCategory.mk n))) :
    affineSubdivisionSingularSimplexChain Y n
        ((TopCat.toSSet.map f).app _ x) =
      affineSubdivisionSingularSimplexChain X n x ≫
        (SSet.chainComplexMap (TopCat.toSSet.map f)
          (AddCommGrpCat.of ℤ)).f n := by
  let G := (SSet.chainComplexFunctor AddCommGrpCat).obj
    (AddCommGrpCat.of ℤ)
  have hsset :
      TopCat.toSSet.map (singularSimplexTopCatMap X n x) ≫
          TopCat.toSSet.map f =
        TopCat.toSSet.map
          (singularSimplexTopCatMap Y n
            ((TopCat.toSSet.map f).app _ x)) := by
    rw [← Functor.map_comp, ← singularSimplexTopCatMap_map]
  have hmap := G.congr_map hsset
  rw [Functor.map_comp] at hmap
  have hn := congrArg (fun K ↦ K.f n) hmap
  change affineSubdividedSimplexFundamentalChain n ≫
      (SSet.chainComplexMap
        (TopCat.toSSet.map
          (singularSimplexTopCatMap Y n
            ((TopCat.toSSet.map f).app _ x)))
        (AddCommGrpCat.of ℤ)).f n =
    (affineSubdividedSimplexFundamentalChain n ≫
      (SSet.chainComplexMap
        (TopCat.toSSet.map (singularSimplexTopCatMap X n x))
        (AddCommGrpCat.of ℤ)).f n) ≫
      (SSet.chainComplexMap (TopCat.toSSet.map f)
        (AddCommGrpCat.of ℤ)).f n
  rw [Category.assoc]
  change _ = affineSubdividedSimplexFundamentalChain n ≫
    ((G.map (TopCat.toSSet.map (singularSimplexTopCatMap X n x))).f n ≫
      (G.map (TopCat.toSSet.map f)).f n)
  change (G.map (TopCat.toSSet.map (singularSimplexTopCatMap X n x))).f n ≫
      (G.map (TopCat.toSSet.map f)).f n = _ at hn
  rw [hn]

/-- 奇异单纯形各面的仿射细分的交错和。 -/
noncomputable def affineSubdivisionSingularSimplexAlternatingFaceChain
    (X : TopCat.{0}) (n : ℕ)
    (x : (TopCat.toSSet.obj X).obj
      (Opposite.op (SimplexCategory.mk (n + 1)))) :
    AddCommGrpCat.of ℤ ⟶
      ((TopCat.toSSet.obj X).chainComplex (AddCommGrpCat.of ℤ)).X n :=
  ∑ p : Fin (n + 2), (-1 : ℤ) ^ p.val •
    affineSubdivisionSingularSimplexChain X n
      ((TopCat.toSSet.obj X).δ p x)

/-- 单个奇异单纯形的仿射细分的边界等于其各面细分的
交错和。 -/
theorem affineSubdivisionSingularSimplexChain_boundary
    (X : TopCat.{0}) (n : ℕ)
    (x : (TopCat.toSSet.obj X).obj
      (Opposite.op (SimplexCategory.mk (n + 1)))) :
    affineSubdivisionSingularSimplexChain X (n + 1) x ≫
        ((TopCat.toSSet.obj X).chainComplex
          (AddCommGrpCat.of ℤ)).d (n + 1) n =
      affineSubdivisionSingularSimplexAlternatingFaceChain X n x := by
  let F := SSet.chainComplexMap
    (TopCat.toSSet.map (singularSimplexTopCatMap X (n + 1) x))
    (AddCommGrpCat.of ℤ)
  change (affineSubdividedSimplexFundamentalChain (n + 1) ≫
    F.f (n + 1)) ≫ _ = _
  calc
    _ = affineSubdividedSimplexFundamentalChain (n + 1) ≫
        (F.f (n + 1) ≫ _) := Category.assoc _ _ _
    _ = affineSubdividedSimplexFundamentalChain (n + 1) ≫
        (_ ≫ F.f n) := by rw [F.comm]
    _ = (affineSubdividedSimplexFundamentalChain (n + 1) ≫
        ((TopCat.toSSet.obj
          (TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 2))))).chainComplex
            (AddCommGrpCat.of ℤ)).d (n + 1) n) ≫ F.f n :=
      (Category.assoc _ _ _).symm
    _ = affineSubdividedSimplexExpectedBoundaryChain n ≫ F.f n := by
      rw [affineSubdividedSimplexFundamentalChain_boundary_expected]
    _ = affineSubdivisionSingularSimplexAlternatingFaceChain X n x := by
      rw [affineSubdividedSimplexExpectedBoundaryChain,
        Preadditive.sum_comp,
        affineSubdivisionSingularSimplexAlternatingFaceChain]
      apply Finset.sum_congr rfl
      intro p _
      simp only [Preadditive.zsmul_comp, Category.assoc]
      apply congrArg (fun f ↦ ((-1 : ℤ) ^ p.val) • f)
      let G := (SSet.chainComplexFunctor AddCommGrpCat).obj
        (AddCommGrpCat.of ℤ)
      have hsset :
          TopCat.toSSet.map (standardSimplexFaceTopCatMap n p) ≫
              TopCat.toSSet.map
                (singularSimplexTopCatMap X (n + 1) x) =
            TopCat.toSSet.map
              (singularSimplexTopCatMap X n
                ((TopCat.toSSet.obj X).δ p x)) := by
        rw [← Functor.map_comp, singularSimplexTopCatMap_delta]
      have hmap := G.congr_map hsset
      rw [Functor.map_comp] at hmap
      have hn := congrArg (fun K ↦ K.f n) hmap
      change (SSet.chainComplexMap
          (TopCat.toSSet.map (standardSimplexFaceTopCatMap n p))
          (AddCommGrpCat.of ℤ)).f n ≫ F.f n =
        (SSet.chainComplexMap
          (TopCat.toSSet.map
            (singularSimplexTopCatMap X n
              ((TopCat.toSSet.obj X).δ p x)))
          (AddCommGrpCat.of ℤ)).f n at hn
      rw [affineSubdivisionSingularSimplexChain, hn]

/-- 整系数奇异链上的逐次仿射重心细分算子。 -/
noncomputable def affineSingularSubdivisionComponent
    (X : TopCat.{0}) (n : ℕ) :
    ((TopCat.toSSet.obj X).chainComplex (AddCommGrpCat.of ℤ)).X n ⟶
      ((TopCat.toSSet.obj X).chainComplex (AddCommGrpCat.of ℤ)).X n :=
  Sigma.desc (affineSubdivisionSingularSimplexChain X n)

@[reassoc (attr := simp)]
theorem iota_affineSingularSubdivisionComponent
    (X : TopCat.{0}) (n : ℕ)
    (x : (TopCat.toSSet.obj X).obj
      (Opposite.op (SimplexCategory.mk n))) :
    (TopCat.toSSet.obj X).ιChainComplex x ≫
        affineSingularSubdivisionComponent X n =
      affineSubdivisionSingularSimplexChain X n x := by
  apply Sigma.ι_comp_desc

/-- 各次仿射奇异细分算子均具有自然性。 -/
theorem affineSingularSubdivisionComponent_naturality
    {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) :
    (SSet.chainComplexMap (TopCat.toSSet.map f)
        (AddCommGrpCat.of ℤ)).f n ≫
      affineSingularSubdivisionComponent Y n =
    affineSingularSubdivisionComponent X n ≫
      (SSet.chainComplexMap (TopCat.toSSet.map f)
        (AddCommGrpCat.of ℤ)).f n := by
  apply (TopCat.toSSet.obj X).chainComplex_hom_ext
  intro x
  rw [← Category.assoc, SSet.ι_chainComplexMap_f, iota_affineSingularSubdivisionComponent,
    ← Category.assoc, iota_affineSingularSubdivisionComponent,
    affineSubdivisionSingularSimplexChain_naturality]

/-- 仿射奇异细分的各分量与边界映射可交换。 -/
theorem affineSingularSubdivisionComponents_commute
    (X : TopCat.{0}) (n : ℕ) :
    affineSingularSubdivisionComponent X (n + 1) ≫
        ((TopCat.toSSet.obj X).chainComplex
          (AddCommGrpCat.of ℤ)).d (n + 1) n =
      ((TopCat.toSSet.obj X).chainComplex
        (AddCommGrpCat.of ℤ)).d (n + 1) n ≫
        affineSingularSubdivisionComponent X n := by
  apply (TopCat.toSSet.obj X).chainComplex_hom_ext
  intro x
  rw [← Category.assoc, iota_affineSingularSubdivisionComponent,
    affineSubdivisionSingularSimplexChain_boundary, ← Category.assoc,
    SSet.ιChainComplex_d, Preadditive.sum_comp]
  simp only [Preadditive.zsmul_comp,
    iota_affineSingularSubdivisionComponent]
  rfl

/-- 拓扑空间的整系数奇异链
复形上的仿射重心细分自同态。 -/
noncomputable def affineSingularSubdivisionChainMap
    (X : TopCat.{0}) :
    (TopCat.toSSet.obj X).chainComplex (AddCommGrpCat.of ℤ) ⟶
      (TopCat.toSSet.obj X).chainComplex (AddCommGrpCat.of ℤ) :=
  ChainComplex.ofHom (affineSingularSubdivisionComponent X)
    (affineSingularSubdivisionComponents_commute X)

@[simp]
theorem affineSingularSubdivisionChainMap_f
    (X : TopCat.{0}) (n : ℕ) :
    (affineSingularSubdivisionChainMap X).f n =
      affineSingularSubdivisionComponent X n :=
  rfl

/-- 仿射奇异细分的链自同态关于连续映射具有自然性。 -/
theorem affineSingularSubdivisionChainMap_naturality
    {X Y : TopCat.{0}} (f : X ⟶ Y) :
    SSet.chainComplexMap (TopCat.toSSet.map f)
        (AddCommGrpCat.of ℤ) ≫
      affineSingularSubdivisionChainMap Y =
    affineSingularSubdivisionChainMap X ≫
      SSet.chainComplexMap (TopCat.toSSet.map f)
        (AddCommGrpCat.of ℤ) := by
  apply HomologicalComplex.Hom.ext
  funext n
  exact affineSingularSubdivisionComponent_naturality f n

end
end

end
end

end OAI.AlgebraicTopology.Singular.SubdivisionAffine
