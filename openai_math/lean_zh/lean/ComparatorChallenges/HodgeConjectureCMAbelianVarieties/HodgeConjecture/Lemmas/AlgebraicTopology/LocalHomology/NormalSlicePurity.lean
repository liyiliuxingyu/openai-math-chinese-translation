/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.LocalHomologyVanishing
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.RelativeHomotopyInvariance

namespace OAI.AlgebraicTopology.LocalHomology.NormalSlicePurity

/-!
# 乘积型支撑集的法切片归约

收缩切向坐标，得到从
`(E × ℂ^c, E × (ℂ^c \ {0}))` 到法向去点空间对的链同伦等价，因此同调和
上同调上的同构由投影和零截面给出。指定的
相对类是归一化的 `standardComplexLocalClass` 的像。这就是
光滑支撑集纯性所需的乘积模型计算。
-/

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits

section
namespace Singular

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℕ)

/-- 设 `E` 为实赋范向量空间，`c ∈ ℕ`。此拓扑空间对为 `(E × ℂ^c, E × (ℂ^c
\ {0}))`，其中子空间由法向坐标非零的点组成。 -/
abbrev normalSlicePair : TopPair :=
  TopPair.ofSubset (X := TopCat.of (E × (Fin c → ℂ))) {z | z.2 ≠ 0}

/-- 设 `E` 为实赋范向量空间，`c ∈ ℕ`。此空间对映射 `(E × ℂ^c, E × (ℂ^c \ {0}))
→ (ℂ^c,ℂ^c \ {0})` 为投影 `(u,v) ↦ v`。 -/
def normalSliceProjection : normalSlicePair E c ⟶ _root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℂ c :=
  TopPair.ofHom (TopCat.ofHom ⟨Prod.snd, continuous_snd⟩)
    (TopCat.ofHom ⟨fun z => ⟨z.1.2, z.2⟩,
      by fun_prop⟩) (by ext z; rfl)

/-- 设 `E` 为实赋范向量空间，`c ∈ ℕ`。此空间对映射 `(ℂ^c,ℂ^c \ {0}) → (E ×
ℂ^c,E × (ℂ^c \ {0}))` 将 `v` 映为 `(0,v)`。 -/
def normalSliceSection : _root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℂ c ⟶ normalSlicePair E c :=
  TopPair.ofHom (TopCat.ofHom ⟨fun z => (0, z), continuous_const.prodMk continuous_id⟩)
    (TopCat.ofHom ⟨fun z => ⟨(0, z.1), z.2⟩, by fun_prop⟩) (by ext z; rfl)

omit [NormedSpace ℝ E] in
@[simp] theorem normalSliceSection_projection :
    normalSliceSection E c ≫ normalSliceProjection E c = 𝟙 _ := rfl

/-- 设 `E` 为实赋范向量空间，`c ∈ ℕ`。在空间对 `(E × ℂ^c,E × (ℂ^c \ {0}))` 上，
当 `0 ≤ t ≤ 1` 时，公式 `(t,(u,v)) ↦ (tu,v)` 定义了连接两个映射的同伦，
起点是到切向零截面的投影，终点是恒等映射。在整个同伦过程中，子空间上各点的法向坐标
始终非零。 -/
def normalSliceContraction :
    TopPair.Homotopy (normalSliceProjection E c ≫ normalSliceSection E c)
      (𝟙 (normalSlicePair E c)) where
  fst :=
    { toFun := fun tz : unitInterval × (E × (Fin c → ℂ)) =>
        ((tz.1 : ℝ) • tz.2.1, tz.2.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun z => Prod.ext (zero_smul ℝ z.1) rfl
      map_one_left := fun z => Prod.ext (one_smul ℝ z.1) rfl }
  snd :=
    { toFun := fun tz => ⟨((tz.1 : ℝ) • tz.2.1.1, tz.2.1.2), tz.2.2⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun z => Subtype.ext (Prod.ext (zero_smul ℝ z.1.1) rfl)
      map_one_left := fun z => Subtype.ext (Prod.ext (one_smul ℝ z.1.1) rfl) }
  w := rfl

/-- 设 `E` 为实赋范向量空间，`c ∈ ℕ`。空间对
`(E × ℂ^c,E × (ℂ^c \ {0}))` 和 `(ℂ^c,ℂ^c \ {0})` 的有理系数相对奇异链复形同伦等价。这个
等价利用了投影 `(u,v) ↦ v`、截面 `v ↦ (0,v)` 以及
由 `(t,(u,v)) ↦ (tu,v)` 诱导的棱柱链同伦。 -/
def normalSliceRelativeChainHomotopyEquiv :
    HomotopyEquiv ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainFunctor ℚ).obj (normalSlicePair E c))
      ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainFunctor ℚ).obj (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℂ c)) where
  hom := (_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainFunctor ℚ).map (normalSliceProjection E c)
  inv := (_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainFunctor ℚ).map (normalSliceSection E c)
  homotopyHomInvId :=
    (Homotopy.ofEq ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainFunctor ℚ).map_comp
        (normalSliceProjection E c) (normalSliceSection E c)).symm).trans
      (((_root_.OAI.AlgebraicTopology.Singular.RelativeHomotopyInvariance.TopPair.Homotopy.relativeChainHomotopy (R := ℚ) (normalSliceContraction E c))).trans
        (Homotopy.ofEq ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainFunctor ℚ).map_id (normalSlicePair E c))))
  homotopyInvHomId := Homotopy.ofEq (by
    rw [← CategoryTheory.Functor.map_comp, normalSliceSection_projection,
      CategoryTheory.Functor.map_id])

/-- 设 `E` 为实赋范向量空间，`c ∈ ℕ`。到法向坐标的投影诱导出
同构 `H_n(E × ℂ^c,E × (ℂ^c \ {0});ℚ) ≅ H_n(ℂ^c,ℂ^c \ {0};ℚ)`。其逆由
`v ↦ (0,v)` 诱导。 -/
def normalSliceRelativeHomologyIso (n : ℕ) :
    _root_.OAI.AlgebraicTopology.Singular.Cohomology.RelativeHomology ℚ (normalSlicePair E c) n ≅
      _root_.OAI.AlgebraicTopology.Singular.Cohomology.RelativeHomology ℚ (_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.puncturedPair ℂ c) n :=
  (normalSliceRelativeChainHomotopyEquiv E c).toHomologyIso n

@[simp] theorem normalSliceRelativeHomologyIso_hom (n : ℕ) :
    (normalSliceRelativeHomologyIso E c n).hom.hom =
      _root_.OAI.AlgebraicTopology.Singular.CohomologyTo.relativeHomologyMap ℚ n (normalSliceProjection E c) := rfl

@[simp] theorem normalSliceRelativeHomologyIso_inv (n : ℕ) :
    (normalSliceRelativeHomologyIso E c n).inv.hom =
      _root_.OAI.AlgebraicTopology.Singular.CohomologyTo.relativeHomologyMap ℚ n (normalSliceSection E c) := rfl

/-- 设 `E` 为实赋范向量空间，`c ∈ ℕ`。这里给出的 `H_{2c}(E × ℂ^c,E × (ℂ^c \
{0});ℚ)` 中的类是 `H_{2c}(ℂ^c,ℂ^c \ {0};ℚ)` 中选定的局部类在 `v ↦ (0,v)` 下的像。
该局部类由标准实单纯形类借助 `ℂ^c` 上按规定顺序排列的实部
和虚部坐标得到。 -/
def normalSliceClass : _root_.OAI.AlgebraicTopology.Singular.Cohomology.RelativeHomology ℚ (normalSlicePair E c) (2 * c) :=
  _root_.OAI.AlgebraicTopology.Singular.CohomologyTo.relativeHomologyMap ℚ (2 * c) (normalSliceSection E c) (_root_.OAI.AlgebraicTopology.LocalHomology.ComplexClass.Singular.standardComplexLocalClass ℚ c)

@[simp] theorem normalSliceProjection_class :
    _root_.OAI.AlgebraicTopology.Singular.CohomologyTo.relativeHomologyMap ℚ (2 * c) (normalSliceProjection E c) (normalSliceClass E c) =
      _root_.OAI.AlgebraicTopology.LocalHomology.ComplexClass.Singular.standardComplexLocalClass ℚ c := by
  exact ConcreteCategory.congr_hom (normalSliceRelativeHomologyIso E c (2 * c)).inv_hom_id _

end Singular
end

end

end OAI.AlgebraicTopology.LocalHomology.NormalSlicePurity
