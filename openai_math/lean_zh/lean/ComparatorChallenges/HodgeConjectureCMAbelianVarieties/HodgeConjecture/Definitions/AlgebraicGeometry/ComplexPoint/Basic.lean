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
import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
import Mathlib.Algebra.Category.Ring.Topology
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.Topology.Algebra.IsOpenUnits

import HodgeConjecture.Mathlib.CategoryTheory.ConcreteCategory.Notation
import HodgeConjecture.Mathlib.Topology.Algebra.IsOpenUnits

namespace OAI.AlgebraicGeometry.ComplexPoint.Basic

open _root_.AlgebraicGeometry

/-!
# 交换环上的点与解析化

设 `R` 为交换环，`X : Over (Spec R)` 为其上的概形。一个 `R`-点是一个态射
`Over.mk (𝟙 (Spec R)) ⟶ X`。结构态射与 `X` 封装在一起，`map` 则是
这个切片范畴中的复合。这些构造只要求 `R` 是交换环。

凡是要谈论一个 `R`-点所对应的*那个*底层点，都需要 `Spec R` 有唯一的
闭点，故从 `stalkData` 开始假设 `R` 是局部环。此时一个 `R`-点确定一个概形点
及一个从该点处的茎出发的局部同态。在包含该点的开集
`U` 上对截面求值，即得环同态 `Γ(X.left, U) ⟶ ↧R`。若开集为仿射开集，
便可将其上的 `R`-点集等同于该同态集的一个子空间。该同态集带有 Mathlib 中的
逐点收敛拓扑，将这些仿射坐标图粘合就得到解析拓扑。
只要 `R` 上的乘法连续且 `R` 的可逆元构成开集，该拓扑就存在，故这一构造适用于 `ℝ`、
`p` 进域以及 `ℤ_p`。

`analyticTopology_eq_generateFrom` 给出了与之等价的更初等的描述。解析拓扑
由如下集合生成，即局部正则函数的值落在
`R` 的某个指定开子集内的所有点所成的集合。

在域上，茎同态经剩余域分解，这就是经典描述。
`residueData` 及其相关引理记录了这一点。此时可逆性条件
可改用非零性表述。

复点对应于 `K = ℂ` 的情形。此时将解析化封装成一个从
`Spec ℂ` 上的概形范畴到拓扑空间范畴的函子，于是复代数簇的奇异（上）同调
就是 Mathlib 中所得空间的奇异（上）同调。

`isNoetherian_of_isProjective` 记录了复射影概形是诺特概形这一事实。
-/

section

open _root_.CategoryTheory _root_.Topology
open scoped CommRingCat.HomTopology

section

variable (R : Type) [CommRing R]

/-- 设 `R` 为交换环，`X` 为 `Spec R` 上的概形。`X` 的一个 `R`-点是一个态射
`Spec R → X`，其与结构态射 `X → Spec R` 的复合为恒等态射。 -/
abbrev Point (X : Over (Spec ↧R)) :=
  Over.mk (𝟙 (Spec ↧R)) ⟶ X

namespace Point

variable {R}

section Functoriality

variable {X Y Z : Over (Spec ↧R)}

/-- 设 `R` 为交换环，`f : X → Y` 为 `Spec R` 上的概形态射。它将
`R`-点 `z : Spec R → X` 送到复合态射 `f ∘ z : Spec R → Y`。 -/
noncomputable def map (f : X ⟶ Y) : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point R X → _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point R Y :=
  fun z ↦ z ≫ f

/-- 概形的恒等态射在 `R`-点集上诱导恒等映射。 -/
@[simp]
lemma map_id (z : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point R X) : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map (𝟙 X) z = z := rfl

/-- 概形态射的复合与它们在 `R`-点集上诱导的映射的复合相容。 -/
@[simp]
lemma map_comp_apply (f : X ⟶ Y) (g : Y ⟶ Z) (z : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point R X) :
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map (f ≫ g) z = _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map g (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map f z) := rfl

end Functoriality

section IsLocalRing

variable [IsLocalRing R] {X : Over (Spec ↧R)}

/-- 设 `R` 为交换局部环，`X` 为 `Spec R` 上的概形。一个 `R`-点 `z : Spec R →
X` 确定了 `Spec R` 的唯一闭点的像 `x` 以及一个局部环同态
`𝒪_{X,x} → R`。这里给出由二者组成的有序对，并附有该同态为局部同态的断言。 -/
noncomputable def stalkData (z : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point R X) :
    Σ x : X.left, {f : X.left.presheaf.stalk x ⟶ ↧R // IsLocalHom f.hom} :=
  SpecToEquivOfLocalRing X.left ↧R z.left

/-- 设 `R` 为交换局部环，`X` 为 `Spec R` 上的概形。给定 `R`-点 `z : Spec R
→ X`，这里给出 `Spec R` 的唯一闭点在 `X` 中的像。 -/
noncomputable def underlying (z : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point R X) : X.left := z.stalkData.1

/-- 设 `R` 为交换局部环，`X` 为 `Spec R` 上的概形。给定 `R`-点 `z : Spec R
→ X`，令 `x` 为 `Spec R` 的闭点的像。这里给出由此诱导的、从结构层的茎出发的
局部同态 `𝒪_{X,x} → R`。 -/
noncomputable def stalkHom (z : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point R X) :
    X.left.presheaf.stalk z.underlying ⟶ ↧R := z.stalkData.2.1

instance (z : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point R X) : IsLocalHom z.stalkHom.hom := z.stalkData.2.2

/-- 设 `R` 为交换局部环，`X` 为 `Spec R` 上的概形。给定 Zariski 开集 `U ⊆ X`，
这里给出所有满足如下条件的 `R`-点 `z : Spec R → X` 所成的集合，即 `Spec R` 的唯一闭点
被映入 `U`。 -/
noncomputable def overOpen (U : X.left.Opens) : Set (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point R X) :=
  {z | z.underlying ∈ U}

/-- 设 `R` 为交换局部环，`X` 为 `Spec R` 上的概形。给定 Zariski 开集 `U ⊆ X`，
这里给出附带如下条件的 `R`-点所成的类型，即
`Spec R` 的闭点的像属于 `U`。 -/
abbrev OverOpen (U : X.left.Opens) := {z : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point R X // z.underlying ∈ U}

open scoped Classical in
/-- 设 `R` 为交换局部环，`X` 为 `Spec R` 上的概形。给定正则函数 `s`、
其定义所在的 Zariski 开集 `U` 及一个 `R`-点 `z`。若其底层点 `x` 属于 `U`，
就用 `z` 诱导的茎同态 `𝒪_{X,x} → R` 对 `s` 的芽求值。
当 `x ∉ U` 时，规定取值为零。 -/
noncomputable def evaluate (U : X.left.Opens) (s : Γ(X.left, U))
    (z : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point R X) : R :=
  if hz : z.underlying ∈ U then z.stalkHom (X.left.presheaf.germ U z.underlying hz s) else 0

/-- 限制正则函数不改变它在较小开集内各点处的值。 -/
lemma evaluate_res {U V : X.left.Opens} (hVU : V ≤ U) (s : Γ(X.left, U))
    (z : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point R X) (hz : z ∈ overOpen V) :
    evaluate U s z = evaluate V (X.left.presheaf.map (homOfLE hVU).op s) z := by
  rw [evaluate, dite_eq_left (show z.underlying ∈ U from hVU hz), evaluate,
    dite_eq_left (show z.underlying ∈ V from hz)]
  congr 1
  exact (X.left.presheaf.germ_res_apply (homOfLE hVU) z.underlying hz s).symm

/-- 一个 `R`-点属于某个主开集，当且仅当该主开集的定义函数在此点的值
是可逆元。

在域上，这等价于取值非零，见 `mem_overOpen_basicOpen_iff_evaluate_ne_zero`。 -/
lemma mem_overOpen_basicOpen_iff_isUnit_evaluate {U : X.left.Opens} (s : Γ(X.left, U))
    (z : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point R X) (hz : z ∈ overOpen U) :
    z ∈ overOpen (X.left.basicOpen s) ↔ IsUnit (evaluate U s z) := by
  rw [evaluate, dite_eq_left (show z.underlying ∈ U from hz)]
  rw [isUnit_map_iff z.stalkHom.hom]
  exact X.left.mem_basicOpen s z.underlying hz

/-- 设 `R` 为交换局部环，`X` 为 `Spec R` 上的概形。给定一个 `R`-点，其
底层点 `x` 位于 Zariski 开集 `U` 内。这里的环同态 `Γ(U, 𝒪_X) → R` 先取
截面在 `x` 处的芽，再施以该点诱导的茎映射。 -/
noncomputable def evaluationHom (U : X.left.Opens)
    (z : OverOpen (X := X) U) : Γ(X.left, U) ⟶ ↧R :=
  X.left.presheaf.germ U z.1.underlying z.2 ≫ z.1.stalkHom

@[simp]
lemma evaluationHom_apply (U : X.left.Opens) (z : OverOpen (X := X) U)
    (s : Γ(X.left, U)) : evaluationHom U z s = evaluate U s z.1 := by
  rw [evaluate, dite_eq_left z.2]
  rfl

/-- 在仿射开集的一个主开集上给定正则函数。对该主开集的每个 `R`-点，
函数值均可表示为整个仿射开集上某一正则函数的值除以主开集定义函数
在该点的值的某次幂。

在域上可以直接写成商的形式，见 `exists_evaluate_basicOpen_eq_div`。 -/
lemma exists_evaluate_basicOpen_eq_inverse_mul {U : X.left.Opens} (hU : IsAffineOpen U)
    (f : Γ(X.left, U)) (t : Γ(X.left, X.left.basicOpen f)) :
    ∃ (k : ℕ) (a : Γ(X.left, U)), ∀ z : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point R X,
      z ∈ overOpen (X.left.basicOpen f) →
        evaluate (X.left.basicOpen f) t z =
          Ring.inverse (evaluate U f z ^ k) * evaluate U a z := by
  let := hU.isLocalization_basicOpen f
  obtain ⟨k, a, hta⟩ := IsLocalization.Away.surj f t
  refine ⟨k, a, fun z hz ↦ ?_⟩
  have hzU : z ∈ overOpen U := X.left.basicOpen_le f hz
  have hunit : IsUnit (evaluate U f z) :=
    (mem_overOpen_basicOpen_iff_isUnit_evaluate f z hzU).mp hz
  have key : evaluate (X.left.basicOpen f) t z * evaluate U f z ^ k = evaluate U a z := by
    have hz' : z.underlying ∈ X.left.basicOpen f := hz
    let ψ : Γ(X.left, X.left.basicOpen f) →+* R := (evaluationHom (X.left.basicOpen f) ⟨z, hz⟩).hom
    have hmap := congrArg ψ hta
    rw [evaluate_res (X.left.basicOpen_le f) f z hz, evaluate_res (X.left.basicOpen_le f) a z hz]
    simp only [evaluate, dite_eq_left hz']
    change ψ t * ψ (algebraMap _ _ f) ^ k = ψ (algebraMap _ _ a)
    simpa using hmap
  rw [← key, mul_comm (evaluate (X.left.basicOpen f) t z), ← mul_assoc,
    Ring.inverse_mul_cancel _ (hunit.pow k), one_mul]

@[simp]
lemma underlying_map {Y : Over (Spec ↧R)} (f : X ⟶ Y) (z : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point R X) :
    (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map f z).underlying = f.left z.underlying := rfl

/-- 一个 `R`-点的像所对应的茎同态由函子性得到。 -/
lemma stalkHom_map {Y : Over (Spec ↧R)} (f : X ⟶ Y) (z : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point R X) :
    (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map f z).stalkHom = f.left.stalkMap z.underlying ≫ z.stalkHom :=
  Scheme.stalkClosedPointTo_comp _ _

/-- 拉回概形的开集与取 `R`-点这两种操作可交换。 -/
lemma mem_overOpen_map_iff {Y : Over (Spec ↧R)} (f : X ⟶ Y)
    (z : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point R X) (U : Y.left.Opens) :
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map f z ∈ overOpen U ↔ z ∈ overOpen (f.left ⁻¹ᵁ U) := by
  simp [overOpen]

/-- 对拉回的正则函数求值，等同于先映射该点再对原函数求值。 -/
lemma evaluate_map {Y : Over (Spec ↧R)} (f : X ⟶ Y)
    (U : Y.left.Opens) (s : Γ(Y.left, U)) (z : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point R X) :
    evaluate U s (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map f z) = evaluate (f.left ⁻¹ᵁ U) (f.left.app U s) z := by
  by_cases hx : z.underlying ∈ f.left ⁻¹ᵁ U
  · have hy : f.left z.underlying ∈ U := hx
    rw [evaluate, dite_eq_left (show (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map f z).underlying ∈ U from hy), evaluate,
      dite_eq_left (show z.underlying ∈ f.left ⁻¹ᵁ U from hx), stalkHom_map]
    exact congrArg (CommRingCat.Hom.hom z.stalkHom)
      (f.left.germ_stalkMap_apply U z.underlying hy s)
  · have hy : f.left z.underlying ∉ U := hx
    rw [evaluate, dite_eq_right (show ¬ (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map f z).underlying ∈ U from hy), evaluate,
      dite_eq_right (show ¬ z.underlying ∈ f.left ⁻¹ᵁ U from hx)]

section Topology

variable [TopologicalSpace R]

/-- 设 `R` 为带拓扑的交换局部环，`X` 为 `Spec R` 上的概形。考虑底层点
位于开集 `U` 中的 `R`-点。这里给出由取值于
`Hom(Γ(U, 𝒪_X), R)` 的求值映射诱导的拓扑。同态空间带有
在正则函数上逐点收敛的拓扑。 -/
@[instance_reducible]
noncomputable def chartTopology (U : X.left.Opens) :
    TopologicalSpace (OverOpen (X := X) U) :=
  .induced (evaluationHom U) inferInstance

/-- 设 `R` 为带拓扑的交换局部环，`X` 为 `Spec R` 上的概形。这个集合族
由形如 `{z | underlying(z) ∈ U and s(z) ∈ V}` 的集合组成，其中 `U` 是 `X` 的 Zariski 开集，`s` 是
`U` 上的正则函数，`V` 是 `R` 的开集。这些集合给出了对正则函数取值
的局部条件。 -/
noncomputable def analyticSubbasis : Set (Set (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point R X)) :=
  {W | ∃ (U : X.left.Opens) (s : Γ(X.left, U)) (V : Set R), IsOpen V ∧
    W = overOpen U ∩ evaluate U s ⁻¹' V}

/-- 设 `R` 为带拓扑的交换局部环，`X` 为 `Spec R` 上的概形。在每个仿射开集
上，给其上的点集赋予正则函数求值的逐点收敛拓扑。
这里给出全体 `R`-点上的拓扑，它由各坐标图的包含映射
所余诱导的拓扑取上确界而得。当 `R = ℂ` 时，
这就是复点上的解析拓扑。 -/
@[instance_reducible]
noncomputable instance analyticTopology : TopologicalSpace (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point R X) :=
  ⨆ U : X.left.affineOpens,
    .coinduced (Subtype.val : OverOpen (X := X) U.1 → _) (chartTopology U.1)

/-- 一个 `R`-点的集合在解析拓扑中为开集，当且仅当它在每个仿射坐标图中
都可由环同态 `Γ(X.left, U) ⟶ ↧R` 所成空间的某个开集截出。 -/
lemma isOpen_analyticTopology_iff {W : Set (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point R X)} :
    IsOpen W ↔ ∀ U : X.left.affineOpens,
      ∃ O : Set (Γ(X.left, U.1) ⟶ ↧R), IsOpen O ∧ evaluationHom U.1 ⁻¹' O = Subtype.val ⁻¹' W := by
  rw [isOpen_iSup_iff]
  exact forall_congr' fun U ↦ isOpen_coinduced.trans isOpen_induced_iff

variable [ContinuousMul R] [IsOpenUnits R]

/-- 用来定义解析拓扑的子基中的每个集合在该拓扑中都是开集。 -/
lemma isOpen_overOpen_inter_preimage (U : X.left.Opens) (s : Γ(X.left, U))
    (V : Set R) (hV : IsOpen V) :
    IsOpen (overOpen U ∩ evaluate U s ⁻¹' V : Set (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point R X)) := by
  rw [isOpen_analyticTopology_iff]
  rintro ⟨W, hW⟩
  refine ⟨⋃ (g : Γ(X.left, W)) (k : ℕ) (a : Γ(X.left, W)) (_ : X.left.basicOpen g ≤ U ⊓ W)
      (_ : ∀ y : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point R X, y ∈ overOpen (X.left.basicOpen g) →
        evaluate U s y = Ring.inverse (evaluate W g y ^ k) * evaluate W a y),
      {φ : Γ(X.left, W) ⟶ ↧R | IsUnit (φ g)} ∩
        (fun φ : Γ(X.left, W) ⟶ ↧R ↦ Ring.inverse (φ g ^ k) * φ a) ⁻¹' V,
      ?_, ?_⟩
  · refine isOpen_iUnion fun g ↦ isOpen_iUnion fun k ↦ isOpen_iUnion fun a ↦
      isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ ?_
    have hg : Continuous fun φ : Γ(X.left, W) ⟶ ↧R ↦ φ g :=
      CommRingCat.HomTopology.continuous_apply (R := ↧R) g
    have ha : Continuous fun φ : Γ(X.left, W) ⟶ ↧R ↦ φ a :=
      CommRingCat.HomTopology.continuous_apply (R := ↧R) a
    have hinv : ContinuousOn (fun φ : Γ(X.left, W) ⟶ ↧R ↦ Ring.inverse (φ g ^ k))
        {φ : Γ(X.left, W) ⟶ ↧R | IsUnit (φ g)} :=
      _root_.OAI.Topology.Algebra.IsOpenUnits.continuousOn_ringInverse.comp (hg.pow k).continuousOn fun _ hφ ↦ hφ.pow k
    exact (hinv.mul ha.continuousOn).isOpen_inter_preimage
      ((_root_.OAI.Topology.Algebra.IsOpenUnits.isOpen_setOf_isUnit _).preimage hg) hV
  · ext z
    have key : ∀ t : Γ(X.left, W), evaluationHom W z t = evaluate W t z.1 :=
      fun t ↦ evaluationHom_apply W z t
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_inter_iff,
      exists_prop, key]
    constructor
    · rintro ⟨g, k, a, hgle, hdiv, hg0, hgV⟩
      have hzg : z.1 ∈ overOpen (X.left.basicOpen g) :=
        (mem_overOpen_basicOpen_iff_isUnit_evaluate g z.1 z.2).mpr hg0
      exact ⟨(hgle.trans inf_le_left) hzg, by rw [hdiv z.1 hzg]; exact hgV⟩
    · rintro ⟨hzU, hzV⟩
      obtain ⟨g, hgle, hzg⟩ :=
        hW.exists_basicOpen_le (⟨z.1.underlying, ⟨hzU, z.2⟩⟩ : (U ⊓ W : X.left.Opens)) z.2
      have hgU : X.left.basicOpen g ≤ U := hgle.trans inf_le_left
      obtain ⟨k, a, hka⟩ :=
        exists_evaluate_basicOpen_eq_inverse_mul (X := X) hW g
          (X.left.presheaf.map (homOfLE hgU).op s)
      have hdiv : ∀ y : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point R X, y ∈ overOpen (X.left.basicOpen g) →
          evaluate U s y = Ring.inverse (evaluate W g y ^ k) * evaluate W a y := fun y hy ↦ by
        rw [evaluate_res hgU s y hy]; exact hka y hy
      refine ⟨g, k, a, hgle, hdiv, ?_, ?_⟩
      · exact (mem_overOpen_basicOpen_iff_isUnit_evaluate g z.1 z.2).mp hzg
      · rw [← hdiv z.1 hzg]; exact hzV

/-- 解析拓扑由局部正则函数的求值生成。

这正是该拓扑的原始描述，即由使局部正则函数的值落在
`R` 的指定开子集内的各个点集生成的拓扑。 -/
lemma analyticTopology_eq_generateFrom :
    (analyticTopology : TopologicalSpace (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point R X)) =
      .generateFrom analyticSubbasis := by
  refine le_antisymm (le_generateFrom ?_) ?_
  · rintro W ⟨U, s, V, hV, rfl⟩
    exact isOpen_overOpen_inter_preimage U s V hV
  · intro W hW
    rw [isOpen_analyticTopology_iff] at hW
    refine (@isOpen_iff_forall_mem_open _
      (.generateFrom (analyticSubbasis (X := X))) _).2 fun z hz ↦ ?_
    obtain ⟨U, hU, hzU, -⟩ :=
      exists_isAffineOpen_mem_and_subset (x := z.underlying) (U := ⊤) trivial
    obtain ⟨O, hO, hWO⟩ := hW ⟨U, hU⟩
    obtain ⟨O', hO', rfl⟩ :=
      (CommRingCat.HomTopology.isEmbedding_hom ↧R Γ(X.left, U)).isInducing.isOpen_iff.mp hO
    have hzO : ⇑(evaluationHom U ⟨z, hzU⟩).hom ∈ O' := by
      have h : (⟨z, hzU⟩ : OverOpen (X := X) U) ∈ Subtype.val ⁻¹' W := hz
      rwa [← hWO] at h
    obtain ⟨I, u, hu, hIO⟩ := isOpen_pi_iff.mp hO' _ hzO
    refine ⟨overOpen U ∩ ⋂ t ∈ (I : Set Γ(X.left, U)), (overOpen U ∩ evaluate U t ⁻¹' u t),
      ?_, ?_, ?_⟩
    · rintro y ⟨hyU, hyu⟩
      have hy : ⇑(evaluationHom U ⟨y, hyU⟩).hom ∈ O' :=
        hIO fun t ht ↦ by
          rw [evaluationHom_apply]
          exact (Set.mem_iInter₂.1 hyu t ht).2
      have hmem : (⟨y, hyU⟩ : OverOpen (X := X) U) ∈
          evaluationHom U ⁻¹' ((fun f : Γ(X.left, U) ⟶ ↧R ↦ ⇑f.hom) ⁻¹' O') := hy
      rwa [hWO] at hmem
    · exact @IsOpen.inter _ (.generateFrom _) _ _
        (TopologicalSpace.isOpen_generateFrom_of_mem ⟨U, 0, Set.univ, isOpen_univ, by simp⟩)
        (@Set.Finite.isOpen_biInter _ _ (.generateFrom _) _ _ I.finite_toSet fun t ht ↦
          TopologicalSpace.isOpen_generateFrom_of_mem ⟨U, t, u t, (hu t ht).1, rfl⟩)
    · refine ⟨hzU, Set.mem_iInter₂.2 fun t ht ↦ ⟨hzU, ?_⟩⟩
      have h2 := (hu t ht).2
      rwa [evaluationHom_apply] at h2

/-- 映入 `R`-点集的映射是否连续，可用定义该拓扑的子基来检验。 -/
lemma continuous_iff_analyticSubbasis {Z : Type*} [TopologicalSpace Z]
    {g : Z → _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point R X} :
    Continuous g ↔ ∀ W ∈ analyticSubbasis (X := X), IsOpen (g ⁻¹' W) := by
  rw [analyticTopology_eq_generateFrom]
  exact continuous_generateFrom_iff

/-- 在由正则函数求值生成的拓扑下，每个 `Spec R` 上的态射
都在 `R`-点集上诱导连续映射。 -/
lemma continuous_map {Y : Over (Spec ↧R)} (f : X ⟶ Y) :
    @Continuous (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point R X) (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point R Y)
      analyticTopology analyticTopology (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map f) := by
  rw [continuous_iff_analyticSubbasis]
  rintro W ⟨U, s, V, hV, rfl⟩
  rw [Set.preimage_inter, Set.preimage_preimage]
  have hover : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map f ⁻¹' overOpen U = overOpen (f.left ⁻¹ᵁ U) :=
    Set.ext fun z ↦ mem_overOpen_map_iff f z U
  have heval : (fun z ↦ evaluate U s (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map f z)) =
      evaluate (f.left ⁻¹ᵁ U) (f.left.app U s) :=
    funext fun z ↦ evaluate_map f U s z
  rw [hover, heval]
  exact isOpen_overOpen_inter_preimage _ _ _ hV

/-- 设 `R` 为乘法连续且可逆元集为开集的交换局部环，`f :
X → Y` 为 `R` 上的概形态射。这里给出 `R`-点集上的连续映射 `z ↦ f ∘ z`，
所用拓扑由局部正则函数的求值定义。 -/
noncomputable def continuousMap {Y : Over (Spec ↧R)} (f : X ⟶ Y) :
    @ContinuousMap (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point R X) (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point R Y)
      analyticTopology analyticTopology :=
  @ContinuousMap.mk _ _ analyticTopology analyticTopology (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map f) (continuous_map f)

/-- 设 `R` 为乘法连续且可逆元集为开集的交换局部环，`e :
X ≅ Y` 为 `R` 上的概形同构。分别与 `e` 和 `e⁻¹` 复合，得到两个
`R`-点空间之间的这个同胚，所用拓扑由正则函数求值定义。 -/
noncomputable def isoMapHomeomorph {Y : Over (Spec ↧R)} (e : X ≅ Y) :
    @Homeomorph (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point R X) (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point R Y)
      analyticTopology analyticTopology :=
  letI : TopologicalSpace (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point R X) := analyticTopology
  letI : TopologicalSpace (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point R Y) := analyticTopology
  { toFun := _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map e.hom
    invFun := _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map e.inv
    left_inv z := by simp [_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map, Category.assoc]
    right_inv z := by simp [_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map, Category.assoc]
    continuous_toFun := continuous_map e.hom
    continuous_invFun := continuous_map e.inv }

@[simp]
lemma isoMapHomeomorph_apply {Y : Over (Spec ↧R)} (e : X ≅ Y)
    (z : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point R X) :
    isoMapHomeomorph e z = _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map e.hom z :=
  rfl

end Topology

end IsLocalRing

end Point

/-- 设 `X` 为 `ℂ` 上的概形。一个复点是 `Spec ℂ` 上的概形态射 `Spec ℂ → X`，
等价地，是一个点连同从其剩余域出发的相容复值同态。 -/
abbrev ComplexSchemePoint (X : Over (Spec ↧ℂ)) := _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point ℂ X

end

end

end OAI.AlgebraicGeometry.ComplexPoint.Basic
