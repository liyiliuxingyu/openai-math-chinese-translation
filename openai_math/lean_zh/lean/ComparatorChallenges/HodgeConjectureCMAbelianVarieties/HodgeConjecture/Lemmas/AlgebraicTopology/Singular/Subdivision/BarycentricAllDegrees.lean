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
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Subdivision.BarycentricChains
import Mathlib.GroupTheory.Perm.Fin

namespace OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees

/-!
本模块移植自 Paul Lezeau 在
`sphere-six-complex` 的拉取请求 #49 中的相应文件，遵循 Apache-2.0 许可协议。

# 各次数上的重心细分基本链

对标准 `n`-单纯形顶点的每个排列，依次取其各个非空前缀，
就得到非空子集偏序集中的一个极大旗。这些旗的带符号和
就是定向重心细分基本链。本文件在 Mathlib 的
`SimplexCategory.sd` 神经模型中构造该链，并将它自然地转移到每个单纯集的
每个单纯形上。
-/

section

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits PartialOrder Simplicial

section
section

/-- 由 `σ` 指定的次序中前 `k+1` 个顶点组成的集合。 -/
noncomputable def permutationPrefixFinset {n : ℕ}
    (σ : Equiv.Perm (Fin (n + 1))) (k : Fin (n + 1)) :
    Finset (ULift.{0} (Fin (n + 1))) :=
  (Finset.Iic k).image (fun i ↦ ULift.up (σ i))

/-- 每个排列前缀均非空。 -/
theorem permutationPrefixFinset_nonempty {n : ℕ}
    (σ : Equiv.Perm (Fin (n + 1))) (k : Fin (n + 1)) :
    (permutationPrefixFinset σ k).Nonempty := by
  refine ⟨ULift.up (σ k), ?_⟩
  simp [permutationPrefixFinset]

/-- 排列的各个前缀按包含关系嵌套。 -/
theorem permutationPrefixFinset_mono {n : ℕ}
    (σ : Equiv.Perm (Fin (n + 1))) :
    Monotone (permutationPrefixFinset σ) := by
  intro i j hij
  apply Finset.image_mono
  intro k hk
  exact Finset.mem_Iic.mpr (le_trans (Finset.mem_Iic.mp hk) hij)

/-- 将排列的一个前缀视为线性有序的顶点集中
的一条非空有限链。 -/
noncomputable def permutationPrefixChain {n : ℕ}
    (σ : Equiv.Perm (Fin (n + 1))) (k : Fin (n + 1)) :
    NonemptyFiniteChains (ULift.{0} (Fin (n + 1))) :=
  _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricChains.nonemptyFiniteChainOfFinset (permutationPrefixFinset σ k)
    (permutationPrefixFinset_nonempty σ k)

/-- 由一个排列的各个前缀链组成的单调极大旗。 -/
noncomputable def permutationMaximalFlagOrderHom {n : ℕ}
    (σ : Equiv.Perm (Fin (n + 1))) :
    Fin (n + 1) →o NonemptyFiniteChains (ULift.{0} (Fin (n + 1))) where
  toFun := permutationPrefixChain σ
  monotone' _ _ hij := permutationPrefixFinset_mono σ hij

/-- 细分模型中对应于一个极大排列旗的 `n`-单纯形。 -/
noncomputable def permutationMaximalFlagSimplex {n : ℕ}
    (σ : Equiv.Perm (Fin (n + 1))) :
    (SimplexCategory.sd.{0}.obj (SimplexCategory.mk n)).obj
      (Opposite.op (SimplexCategory.mk n)) :=
  (permutationMaximalFlagOrderHom σ).monotone.functor

/-- 将排列的符号视为整数系数。 -/
noncomputable def permutationSignInteger {n : ℕ}
    (σ : Equiv.Perm (Fin (n + 1))) : ℤ :=
  Equiv.Perm.sign σ

/-- 交换两个不同位置会使整数定向系数变号。 -/
theorem permutationSignInteger_mul_swap {n : ℕ}
    (σ : Equiv.Perm (Fin (n + 1))) {i j : Fin (n + 1)} (hij : i ≠ j) :
    permutationSignInteger (σ * Equiv.swap i j) =
      -permutationSignInteger σ := by
  rw [permutationSignInteger, permutationSignInteger, Equiv.Perm.sign_mul,
    Equiv.Perm.sign_swap hij]
  norm_num

/-- 一次对换保持一个初始段不变，当且仅当被交换的两个位置
位于分界点的同一侧。 -/
theorem swap_le_iff_of_equiv {n : ℕ} {i j k a : Fin (n + 1)}
    (hk : (i ≤ k ↔ j ≤ k)) :
    Equiv.swap i j a ≤ k ↔ a ≤ k := by
  by_cases hai : a = i
  · subst a
    rw [Equiv.swap_apply_left]
    exact hk.symm
  by_cases haj : a = j
  · subst a
    rw [Equiv.swap_apply_right]
    exact hk
  rw [Equiv.swap_apply_of_ne_of_ne hai haj]

/-- 交换位于分界点同一侧的两个位置，不改变相应的排列前缀。
这就是在计算边界时将内部面配对的组合机制。 -/
theorem permutationPrefixFinset_mul_swap {n : ℕ}
    (σ : Equiv.Perm (Fin (n + 1))) {i j k : Fin (n + 1)}
    (hk : (i ≤ k ↔ j ≤ k)) :
    permutationPrefixFinset (σ * Equiv.swap i j) k =
      permutationPrefixFinset σ k := by
  unfold permutationPrefixFinset
  change (Finset.Iic k).image
      (fun a ↦ ULift.up (σ (Equiv.swap i j a))) =
    (Finset.Iic k).image (fun a ↦ ULift.up (σ a))
  have hs : (Finset.Iic k).image (Equiv.swap i j) = Finset.Iic k := by
    ext a
    simp only [Finset.mem_image, Finset.mem_Iic]
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact (swap_le_iff_of_equiv hk).2 hb
    · intro ha
      refine ⟨Equiv.swap i j a, (swap_le_iff_of_equiv hk).2 ha, ?_⟩
      simp
  calc
    _ = ((Finset.Iic k).image (Equiv.swap i j)).image
        (fun a ↦ ULift.up (σ a)) := by
      rw [Finset.image_image]
      rfl
    _ = _ := by rw [hs]

/-- 删去第 `r` 个位置的前缀后，交换相邻位置 `r` 和 `r+1` 前后
得到的两个极大旗就完全相同。这正是基本链的边界中
成对出现的内部面。 -/
theorem permutationMaximalFlagSimplex_interiorFace_swap {n : ℕ}
    (σ : Equiv.Perm (Fin (n + 2))) (r : Fin (n + 1)) :
    (SimplexCategory.sd.{0}.obj (SimplexCategory.mk (n + 1))).δ r.castSucc
        (permutationMaximalFlagSimplex
          (σ * Equiv.swap r.castSucc r.succ)) =
      (SimplexCategory.sd.{0}.obj (SimplexCategory.mk (n + 1))).δ r.castSucc
        (permutationMaximalFlagSimplex σ) := by
  refine ComposableArrows.ext (fun k ↦ ?_) (fun k hk ↦ ?_)
  ·
    change permutationPrefixChain (σ * Equiv.swap r.castSucc r.succ)
        (r.castSucc.succAbove k) =
      permutationPrefixChain σ (r.castSucc.succAbove k)
    apply NonemptyFiniteChains.ext
    apply permutationPrefixFinset_mul_swap
    have ht : r.castSucc.succAbove k ≠ r.castSucc := Fin.succAbove_ne _ _
    constructor
    · intro h
      have htval : (r.castSucc.succAbove k).val ≠ r.val := by
        intro heq
        apply ht
        exact Fin.ext heq
      change r.val + 1 ≤ (r.castSucc.succAbove k).val
      change r.val ≤ (r.castSucc.succAbove k).val at h
      lia
    · intro h
      exact le_trans r.castSucc_le_succ h
  · apply Subsingleton.elim

/-- `Δ[n]` 的显式细分模型中的
定向重心细分基本 `n`-链。 -/
noncomputable def subdividedSimplexFundamentalChain (n : ℕ) :
    AddCommGrpCat.of ℤ ⟶
      ((SimplexCategory.sd.{0}.obj (SimplexCategory.mk n)).chainComplex
        (AddCommGrpCat.of ℤ)).X n :=
  ∑ σ : Equiv.Perm (Fin (n + 1)),
    permutationSignInteger σ •
      (SimplexCategory.sd.{0}.obj (SimplexCategory.mk n)).ιChainComplex
        (permutationMaximalFlagSimplex σ)

/-- 将各次数的基本链转移到 Mathlib 的左 Kan 延拓模型
`sd Δ[n]` 后得到的链。 -/
noncomputable def subdividedStandardSimplexFundamentalChain (n : ℕ) :
    AddCommGrpCat.of ℤ ⟶
      ((SSet.sd.obj (Δ[n] : SSet.{0})).chainComplex
        (AddCommGrpCat.of ℤ)).X n :=
  subdividedSimplexFundamentalChain n ≫
    (SSet.chainComplexMap (SSet.stdSimplex.sdIso.inv.app (SimplexCategory.mk n))
      (AddCommGrpCat.of ℤ)).f n

/-- 与任意 `n`-单纯形相伴的重心细分基本链。 -/
noncomputable def barycentricSubdivisionSimplexChain
    (X : SSet.{0}) (n : ℕ)
    (x : X.obj (Opposite.op (SimplexCategory.mk n))) :
    AddCommGrpCat.of ℤ ⟶
      ((SSet.sd.obj X).chainComplex (AddCommGrpCat.of ℤ)).X n :=
  subdividedStandardSimplexFundamentalChain n ≫
    (SSet.chainComplexMap (SSet.sd.map (SSet.yonedaEquiv.symm x))
      (AddCommGrpCat.of ℤ)).f n

/-- 重心细分的 `n` 次分量，在每个单纯形上由该单纯形的带符号
极大旗基本链定义。 -/
noncomputable def barycentricSubdivisionComponent
    (X : SSet.{0}) (n : ℕ) :
    (X.chainComplex (AddCommGrpCat.of ℤ)).X n ⟶
      ((SSet.sd.obj X).chainComplex (AddCommGrpCat.of ℤ)).X n :=
  Sigma.desc (barycentricSubdivisionSimplexChain X n)

@[reassoc (attr := simp)]
theorem iota_barycentricSubdivisionComponent
    (X : SSet.{0}) (n : ℕ)
    (x : X.obj (Opposite.op (SimplexCategory.mk n))) :
    X.ιChainComplex x ≫ barycentricSubdivisionComponent X n =
      barycentricSubdivisionSimplexChain X n x := by
  apply Sigma.ι_comp_desc

/-- 与单纯形相伴的带符号极大旗链关于其所在的单纯集
具有自然性。 -/
theorem barycentricSubdivisionSimplexChain_naturality
    {X Y : SSet.{0}} (f : X ⟶ Y) (n : ℕ)
    (x : X.obj (Opposite.op (SimplexCategory.mk n))) :
    barycentricSubdivisionSimplexChain Y n (f.app _ x) =
      barycentricSubdivisionSimplexChain X n x ≫
        (SSet.chainComplexMap (SSet.sd.map f) (AddCommGrpCat.of ℤ)).f n := by
  rw [barycentricSubdivisionSimplexChain, barycentricSubdivisionSimplexChain,
    ← SSet.yonedaEquiv_symm_comp]
  let F := (SSet.chainComplexFunctor AddCommGrpCat).obj (AddCommGrpCat.of ℤ)
  have hsd := SSet.sd.map_comp (SSet.yonedaEquiv.symm x) f
  have hmap := F.congr_map hsd
  have hn := congrArg (fun k ↦ k.f n) hmap
  rw [hn, Functor.map_comp]
  rfl

/-- 在显式神经模型中，标准 `(n+1)`-单纯形的各余维一的面
经细分后所得基本链的交错和。 -/
noncomputable def subdividedSimplexAlternatingFaceChain (n : ℕ) :
    AddCommGrpCat.of ℤ ⟶
      ((SimplexCategory.sd.{0}.obj (SimplexCategory.mk (n + 1))).chainComplex
        (AddCommGrpCat.of ℤ)).X n :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
    (subdividedSimplexFundamentalChain n ≫
      (SSet.chainComplexMap
        (SimplexCategory.sd.{0}.map (SimplexCategory.δ i))
        (AddCommGrpCat.of ℤ)).f n)

/-- 删除内部位置 `r` 处的前缀
对边界的贡献。 -/
noncomputable def subdividedSimplexInteriorFaceSum
    (n : ℕ) (r : Fin (n + 1)) :
    AddCommGrpCat.of ℤ ⟶
      ((SimplexCategory.sd.{0}.obj (SimplexCategory.mk (n + 1))).chainComplex
        (AddCommGrpCat.of ℤ)).X n :=
  ∑ σ : Equiv.Perm (Fin (n + 2)),
    permutationSignInteger σ •
      (SimplexCategory.sd.{0}.obj (SimplexCategory.mk (n + 1))).ιChainComplex
        ((SimplexCategory.sd.{0}.obj (SimplexCategory.mk (n + 1))).δ r.castSucc
          (permutationMaximalFlagSimplex σ))

/-- 所有内部面均两两抵消。对合交换被删前缀所对应的分界处两侧的相邻项，
删除前缀后，两个旗完全相同，而符号相反。 -/
theorem subdividedSimplexInteriorFaceSum_eq_zero
    (n : ℕ) (r : Fin (n + 1)) :
    subdividedSimplexInteriorFaceSum n r = 0 := by
  rw [subdividedSimplexInteriorFaceSum]
  exact Finset.sum_involution
    (fun σ _ ↦ σ * Equiv.swap r.castSucc r.succ)
    (fun σ _ ↦ by
      rw [permutationSignInteger_mul_swap σ Fin.castSucc_lt_succ.ne,
        permutationMaximalFlagSimplex_interiorFace_swap]
      simp)
    (fun σ _ _ ↦ (not_congr Equiv.mul_swap_eq_iff).mpr Fin.castSucc_lt_succ.ne)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun σ _ ↦ Equiv.mul_swap_involutive r.castSucc r.succ σ)

/-- 带符号极大旗链的边界中余下的、由删除最后一个前缀得到的面。 -/
noncomputable def subdividedSimplexOuterFaceSum (n : ℕ) :
    AddCommGrpCat.of ℤ ⟶
      ((SimplexCategory.sd.{0}.obj (SimplexCategory.mk (n + 1))).chainComplex
        (AddCommGrpCat.of ℤ)).X n :=
  ∑ σ : Equiv.Perm (Fin (n + 2)),
    permutationSignInteger σ •
      ((-1 : ℤ) ^ (Fin.last (n + 1)).val •
        (SimplexCategory.sd.{0}.obj (SimplexCategory.mk (n + 1))).ιChainComplex
          ((SimplexCategory.sd.{0}.obj (SimplexCategory.mk (n + 1))).δ
            (Fin.last (n + 1)) (permutationMaximalFlagSimplex σ)))

/-- 两两抵消后，重心细分基本链的边界中只剩下
删除整个顶点集所得的面。 -/
theorem subdividedSimplexFundamentalChain_boundary_eq_outer
    (n : ℕ) :
    subdividedSimplexFundamentalChain (n + 1) ≫
        ((SimplexCategory.sd.{0}.obj (SimplexCategory.mk (n + 1))).chainComplex
          (AddCommGrpCat.of ℤ)).d (n + 1) n =
      subdividedSimplexOuterFaceSum n := by
  rw [subdividedSimplexFundamentalChain, Preadditive.sum_comp]
  simp only [Preadditive.zsmul_comp, SSet.ιChainComplex_d]
  have hsplit (σ : Equiv.Perm (Fin (n + 2))) :
      (∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
          (SimplexCategory.sd.{0}.obj (SimplexCategory.mk (n + 1))).ιChainComplex
            ((SimplexCategory.sd.{0}.obj (SimplexCategory.mk (n + 1))).δ i
              (permutationMaximalFlagSimplex σ)) :
          AddCommGrpCat.of ℤ ⟶
            ((SimplexCategory.sd.{0}.obj (SimplexCategory.mk (n + 1))).chainComplex
              (AddCommGrpCat.of ℤ)).X n) =
        (∑ r : Fin (n + 1), (-1 : ℤ) ^ r.val •
            (SimplexCategory.sd.{0}.obj (SimplexCategory.mk (n + 1))).ιChainComplex
              ((SimplexCategory.sd.{0}.obj (SimplexCategory.mk (n + 1))).δ r.castSucc
                (permutationMaximalFlagSimplex σ))) +
          (-1 : ℤ) ^ (Fin.last (n + 1)).val •
            (SimplexCategory.sd.{0}.obj (SimplexCategory.mk (n + 1))).ιChainComplex
              ((SimplexCategory.sd.{0}.obj (SimplexCategory.mk (n + 1))).δ
                (Fin.last (n + 1)) (permutationMaximalFlagSimplex σ)) := by
    rw [Fin.sum_univ_castSucc]
    rfl
  simp_rw [hsplit, smul_add]
  rw [Finset.sum_add_distrib]
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm]
  have hinterior (r : Fin (n + 1)) :
      (∑ σ : Equiv.Perm (Fin (n + 2)),
        permutationSignInteger σ • (-1 : ℤ) ^ r.val •
          (SimplexCategory.sd.{0}.obj (SimplexCategory.mk (n + 1))).ιChainComplex
            ((SimplexCategory.sd.{0}.obj (SimplexCategory.mk (n + 1))).δ r.castSucc
              (permutationMaximalFlagSimplex σ)) :
        AddCommGrpCat.of ℤ ⟶
          ((SimplexCategory.sd.{0}.obj (SimplexCategory.mk (n + 1))).chainComplex
            (AddCommGrpCat.of ℤ)).X n) = 0 := by
    calc
      _ = (-1 : ℤ) ^ r.val • subdividedSimplexInteriorFaceSum n r := by
        rw [subdividedSimplexInteriorFaceSum, Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro σ _
        simp only [smul_smul]
        rw [mul_comm]
      _ = 0 := by rw [subdividedSimplexInteriorFaceSum_eq_zero, smul_zero]
  simp_rw [hinterior]
  simp only [Finset.sum_const_zero, zero_add]
  rfl

/-- 将 `stdSimplex.sdIso.inv` 的自然性转移到固定次数的整系数链上。 -/
theorem subdividedStandardSimplexFace_naturality
    (n : ℕ) (i : Fin (n + 2)) :
    (SSet.chainComplexMap
          (SimplexCategory.sd.{0}.map (SimplexCategory.δ i))
          (AddCommGrpCat.of ℤ)).f n ≫
        (SSet.chainComplexMap
          (SSet.stdSimplex.sdIso.inv.app (SimplexCategory.mk (n + 1)))
          (AddCommGrpCat.of ℤ)).f n =
      (SSet.chainComplexMap
          (SSet.stdSimplex.sdIso.inv.app (SimplexCategory.mk n))
          (AddCommGrpCat.of ℤ)).f n ≫
        (SSet.chainComplexMap
          (SSet.sd.map (SSet.stdSimplex.map (SimplexCategory.δ i)))
          (AddCommGrpCat.of ℤ)).f n := by
  let F := (SSet.chainComplexFunctor AddCommGrpCat).obj (AddCommGrpCat.of ℤ)
  have hnat := SSet.stdSimplex.sdIso.inv.naturality (SimplexCategory.δ i)
  have hmap := F.congr_map hnat
  rw [Functor.map_comp, Functor.map_comp] at hmap
  exact congrArg (fun k ↦ k.f n) hmap

/-- 转移至 `sd Δ[n+1]` 后的面链交错和。 -/
noncomputable def subdividedStandardSimplexAlternatingFaceChain (n : ℕ) :
    AddCommGrpCat.of ℤ ⟶
      ((SSet.sd.obj (Δ[n + 1] : SSet.{0})).chainComplex
        (AddCommGrpCat.of ℤ)).X n :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
    (subdividedStandardSimplexFundamentalChain n ≫
      (SSet.chainComplexMap
        (SSet.sd.map (SSet.stdSimplex.map (SimplexCategory.δ i)))
        (AddCommGrpCat.of ℤ)).f n)

/-- 先细分一个面，再施加其所在单纯形的映射，与直接细分
相应的面单纯形所得结果相同。 -/
theorem subdividedFace_then_simplex_naturality
    {X : SSet.{0}} (n : ℕ)
    (x : X.obj (Opposite.op (SimplexCategory.mk (n + 1))))
    (i : Fin (n + 2)) :
    (SSet.chainComplexMap
          (SSet.sd.map (SSet.stdSimplex.map (SimplexCategory.δ i)))
          (AddCommGrpCat.of ℤ)).f n ≫
        (SSet.chainComplexMap (SSet.sd.map (SSet.yonedaEquiv.symm x))
          (AddCommGrpCat.of ℤ)).f n =
      (SSet.chainComplexMap (SSet.sd.map (SSet.yonedaEquiv.symm (X.δ i x)))
        (AddCommGrpCat.of ℤ)).f n := by
  let F := (SSet.chainComplexFunctor AddCommGrpCat).obj (AddCommGrpCat.of ℤ)
  have hδ := SSet.stdSimplex.δ_comp_yonedaEquiv_symm x i
  have hsd := SSet.sd.congr_map hδ
  have hmap := F.congr_map hsd
  rw [SSet.sd.map_comp, Functor.map_comp] at hmap
  exact congrArg (fun k ↦ k.f n) hmap

/-- 任意单纯形的各个面经重心细分后的交错和。 -/
noncomputable def barycentricSubdivisionAlternatingFaceChain
    (X : SSet.{0}) (n : ℕ)
    (x : X.obj (Opposite.op (SimplexCategory.mk (n + 1)))) :
    AddCommGrpCat.of ℤ ⟶
      ((SSet.sd.obj X).chainComplex (AddCommGrpCat.of ℤ)).X n :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
    barycentricSubdivisionSimplexChain X n (X.δ i x)

end
end

end
end

end OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees
