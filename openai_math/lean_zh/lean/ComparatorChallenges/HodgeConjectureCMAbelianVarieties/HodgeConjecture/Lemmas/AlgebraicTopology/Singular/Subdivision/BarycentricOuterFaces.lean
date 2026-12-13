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

import Mathlib.Logic.Equiv.PartialEquiv

namespace OAI.AlgebraicTopology.Singular.SubdivisionBarycentricOuterFaces

/-!
本模块移植自 Paul Lezeau 在
`sphere-six-complex` 的拉取请求 #49 中的相应文件，遵循 Apache-2.0 许可协议。

# 重心细分基本链的外部面恒等式

本文件按略去的顶点及其补集上的诱导次序，对带符号极大旗之和中
余下的外部面重新编号。由此完成边界计算，
从而无需附加假设便得到自然的重心细分链态射。
-/

section

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits PartialOrder Simplicial

section
section

/-- 在命题相等的意义下，`Finset.image` 不依赖于所选的相等性判定程序。 -/
theorem finsetImage_decidableEq_independent
    {α β : Type*} (d₁ d₂ : DecidableEq β) (f : α → β) (s : Finset α) :
    @Finset.image α β d₁ f s = @Finset.image α β d₂ f s := by
  ext y
  simp only [Finset.mem_image]

/-- 将略去的顶点 `p` 插在其补集的一个排列的末尾。 -/
noncomputable def insertOmittedVertexLast {n : ℕ}
    (p : Fin (n + 2)) (τ : Equiv.Perm (Fin (n + 1))) :
    Equiv.Perm (Fin (n + 2)) where
  toFun := Fin.lastCases p (fun k ↦ p.succAbove (τ k))
  invFun := Fin.succAboveCases p (Fin.last (n + 1))
    (fun k ↦ (τ.symm k).castSucc)
  left_inv i := by refine Fin.lastCases ?_ (fun k ↦ ?_) i <;> simp
  right_inv i := by refine Fin.succAboveCases p ?_ (fun k ↦ ?_) i <;> simp

@[simp]
theorem insertOmittedVertexLast_apply_last {n : ℕ}
    (p : Fin (n + 2)) (τ : Equiv.Perm (Fin (n + 1))) :
    insertOmittedVertexLast p τ (Fin.last (n + 1)) = p := by
  simp [insertOmittedVertexLast]

@[simp]
theorem insertOmittedVertexLast_apply_castSucc {n : ℕ}
    (p : Fin (n + 2)) (τ : Equiv.Perm (Fin (n + 1))) (k : Fin (n + 1)) :
    insertOmittedVertexLast p τ k.castSucc = p.succAbove (τ k) := by
  simp [insertOmittedVertexLast]

/-- 每个排列唯一确定一个略去的末顶点及其补集的一个排列，
反之亦然。 -/
noncomputable def insertOmittedVertexLastEquiv (n : ℕ) :
    Fin (n + 2) × Equiv.Perm (Fin (n + 1)) ≃
      Equiv.Perm (Fin (n + 2)) :=
  Equiv.ofBijective (fun pτ ↦ insertOmittedVertexLast pτ.1 pτ.2) <| by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · rintro ⟨p, τ⟩ ⟨q, υ⟩ h
      have hp := congrArg (fun σ ↦ σ (Fin.last (n + 1))) h
      simp only [insertOmittedVertexLast_apply_last] at hp
      subst q
      congr 1
      refine Equiv.ext fun k ↦ p.succAbove_right_injective ?_
      have hk := congrArg (fun σ ↦ σ k.castSucc) h
      simpa only [insertOmittedVertexLast_apply_castSucc] using hk
    · simp [Fintype.card_prod, Fintype.card_perm, Nat.factorial_succ]

@[simp]
theorem insertOmittedVertexLastEquiv_apply
    (n : ℕ) (pτ : Fin (n + 2) × Equiv.Perm (Fin (n + 1))) :
    insertOmittedVertexLastEquiv n pτ =
      insertOmittedVertexLast pτ.1 pτ.2 :=
  rfl

/-- 重新编号所用的等价映射在第一坐标记录略去的末顶点。 -/
@[simp]
theorem insertOmittedVertexLastEquiv_symm_fst
    (n : ℕ) (σ : Equiv.Perm (Fin (n + 2))) :
    ((insertOmittedVertexLastEquiv n).symm σ).1 = σ (Fin.last (n + 1)) := by
  let pτ := (insertOmittedVertexLastEquiv n).symm σ
  have h := (insertOmittedVertexLastEquiv n).apply_symm_apply σ
  change insertOmittedVertexLast pτ.1 pτ.2 = σ at h
  have hlast := congrArg (fun e ↦ e (Fin.last (n + 1))) h
  simpa only [insertOmittedVertexLast_apply_last] using hlast

/-- `Fin.castSucc` 将 `Fin (n+1)` 与末顶点以外的所有顶点等同。 -/
def finCastSuccEquivNotLast (n : ℕ) :
    Fin (n + 1) ≃ {i : Fin (n + 2) // i ≠ Fin.last (n + 1)} where
  toFun i := ⟨i.castSucc, Fin.castSucc_lt_last i |>.ne⟩
  invFun i := i.1.castPred i.2
  left_inv _ := Fin.castPred_castSucc
  right_inv i := Subtype.ext (Fin.castSucc_castPred i.1 i.2)

/-- 将末顶点插在最后即得到原排列的一个延拓，且该延拓固定此顶点。 -/
theorem insertOmittedVertexLast_last_eq_extendDomain
    {n : ℕ} (τ : Equiv.Perm (Fin (n + 1))) :
    insertOmittedVertexLast (Fin.last (n + 1)) τ =
      τ.extendDomain (finCastSuccEquivNotLast n) := by
  apply Equiv.ext
  intro i
  refine Fin.lastCases ?_ (fun k ↦ ?_) i
  · rw [insertOmittedVertexLast_apply_last]
    symm
    apply Equiv.Perm.extendDomain_apply_not_subtype
    simp
  · rw [insertOmittedVertexLast_apply_castSucc]
    change (Fin.last (n + 1)).succAbove (τ k) =
      τ.extendDomain (finCastSuccEquivNotLast n) ↑((finCastSuccEquivNotLast n) k)
    rw [Equiv.Perm.extendDomain_apply_image τ (finCastSuccEquivNotLast n) k]
    simp [finCastSuccEquivNotLast]

/-- 将 `p` 插在末尾可分解为两个步骤，先施以从末顶点到 `p` 的保序循环置换，
再施以补集排列的延拓。 -/
theorem insertOmittedVertexLast_eq_cycle_mul_extend {n : ℕ}
    (p : Fin (n + 2)) (τ : Equiv.Perm (Fin (n + 1))) :
    insertOmittedVertexLast p τ =
      p.cycleIcc (Fin.last (n + 1)) *
        τ.extendDomain (finCastSuccEquivNotLast n) := by
  rw [← insertOmittedVertexLast_last_eq_extendDomain]
  apply Equiv.ext
  intro i
  refine Fin.lastCases ?_ (fun k ↦ ?_) i
  · rw [insertOmittedVertexLast_apply_last, Equiv.Perm.mul_apply,
      insertOmittedVertexLast_apply_last]
    exact (Fin.cycleIcc_of_last (Fin.le_last p)).symm
  · rw [insertOmittedVertexLast_apply_castSucc, Equiv.Perm.mul_apply,
      insertOmittedVertexLast_apply_castSucc]
    exact (congrFun
      (Fin.cycleIcc_comp_succAbove p (Fin.last (n + 1)) (Fin.le_last p)) (τ k)).symm

/-- 将略去的顶点 `p` 插在末尾后所得排列的符号。 -/
theorem permutationSignInteger_insertOmittedVertexLast {n : ℕ}
    (p : Fin (n + 2)) (τ : Equiv.Perm (Fin (n + 1))) :
    _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.permutationSignInteger (insertOmittedVertexLast p τ) =
      (-1 : ℤ) ^ (n + 1 - p.val) * _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.permutationSignInteger τ := by
  rw [insertOmittedVertexLast_eq_cycle_mul_extend]
  simp only [_root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.permutationSignInteger, Equiv.Perm.sign_mul,
    Equiv.Perm.sign_extendDomain, Fin.sign_cycleIcc_of_le (Fin.le_last p),
    Fin.val_last]
  simp

/-- 乘以最后一个面的边界符号后，恰好得到略去该顶点时
通常采用的符号。 -/
theorem outerFaceCoefficient_insertOmittedVertexLast {n : ℕ}
    (p : Fin (n + 2)) (τ : Equiv.Perm (Fin (n + 1))) :
    _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.permutationSignInteger (insertOmittedVertexLast p τ) * (-1 : ℤ) ^ (n + 1) =
      (-1 : ℤ) ^ p.val * _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.permutationSignInteger τ := by
  rw [permutationSignInteger_insertOmittedVertexLast]
  have hp : p.val ≤ n + 1 := Nat.le_of_lt_succ p.isLt
  have hadd : n + 1 - p.val + p.val = n + 1 := Nat.sub_add_cancel hp
  nth_rewrite 2 [← hadd]
  rw [pow_add]
  calc
    (-1 : ℤ) ^ (n + 1 - p.val) * _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.permutationSignInteger τ *
          ((-1 : ℤ) ^ (n + 1 - p.val) * (-1 : ℤ) ^ p.val) =
        (((-1 : ℤ) ^ (n + 1 - p.val)) *
          ((-1 : ℤ) ^ (n + 1 - p.val))) *
            ((-1 : ℤ) ^ p.val * _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.permutationSignInteger τ) := by ring
    _ = ((-1 : ℤ) * (-1 : ℤ)) ^ (n + 1 - p.val) *
          ((-1 : ℤ) ^ p.val * _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.permutationSignInteger τ) := by rw [mul_pow]
    _ = _ := by norm_num

/-- 从插入顶点后的排列中删去最后一个前缀（即全集），得到的正是
略去 `p` 所得面的细分。 -/
theorem permutationMaximalFlagSimplex_outerFace_insert {n : ℕ}
    (p : Fin (n + 2)) (τ : Equiv.Perm (Fin (n + 1))) :
    (SimplexCategory.sd.{0}.obj (SimplexCategory.mk (n + 1))).δ (Fin.last (n + 1))
        (_root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.permutationMaximalFlagSimplex (insertOmittedVertexLast p τ)) =
      (SimplexCategory.sd.{0}.map (SimplexCategory.δ p)).app
        (Opposite.op (SimplexCategory.mk n))
        (_root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.permutationMaximalFlagSimplex τ) := by
  refine ComposableArrows.ext (fun k ↦ ?_) (fun k hk ↦ ?_)
  · change _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.permutationPrefixChain (insertOmittedVertexLast p τ)
      ((Fin.last (n + 1)).succAbove k) =
        (_root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.permutationPrefixChain τ k).map
          (SimplexCategory.toPartOrd.{0}.map (SimplexCategory.δ p)).hom
    apply NonemptyFiniteChains.ext
    have hfinset :
        _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.permutationPrefixFinset (insertOmittedVertexLast p τ)
            ((Fin.last (n + 1)).succAbove k) =
          Finset.image (fun i : ULift.{0} (Fin (n + 1)) ↦
            ULift.up (p.succAbove i.down)) (_root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.permutationPrefixFinset τ k) := by
      rw [Fin.succAbove_last]
      unfold _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.permutationPrefixFinset
      rw [← Fin.finsetImage_castSucc_Iic k, Finset.image_image, Finset.image_image]
      apply Finset.image_congr
      intro a ha
      simp
    unfold _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.permutationPrefixChain _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricChains.nonemptyFiniteChainOfFinset NonemptyFiniteChains.map
    dsimp only
    have hmap (i : ULift.{0} (Fin (n + 1))) :
        (SimplexCategory.toPartOrd.{0}.map (SimplexCategory.δ p)).hom i =
          ULift.up (p.succAbove i.down) := by
      induction i
      rfl
    calc
      _ = Finset.image (fun i : ULift.{0} (Fin (n + 1)) ↦
          ULift.up (p.succAbove i.down)) (_root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.permutationPrefixFinset τ k) := hfinset
      _ = _ := by
        rw [show (fun i : ULift.{0} (Fin (n + 1)) ↦
          ULift.up (p.succAbove i.down)) =
            (SimplexCategory.toPartOrd.{0}.map (SimplexCategory.δ p)).hom from
              funext (fun i ↦ (hmap i).symm)]
        apply finsetImage_decidableEq_independent
  · apply Subsingleton.elim

/-- 将余下的外部面重新编号，得到单纯形各个面的细分的交错和。 -/
theorem barycentricOuterFaceIdentity (n : ℕ) :
    _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.subdividedSimplexOuterFaceSum n = _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.subdividedSimplexAlternatingFaceChain n := by
  rw [_root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.subdividedSimplexOuterFaceSum, _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.subdividedSimplexAlternatingFaceChain,
    ← Equiv.sum_comp (insertOmittedVertexLastEquiv n), Fintype.sum_prod_type]
  simp only [insertOmittedVertexLastEquiv_apply, smul_smul, Fin.val_last,
    outerFaceCoefficient_insertOmittedVertexLast,
    permutationMaximalFlagSimplex_outerFace_insert]
  simp_rw [_root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.subdividedSimplexFundamentalChain, Preadditive.sum_comp,
    Preadditive.zsmul_comp, Finset.smul_sum, SSet.ι_chainComplexMap_f]
  simp only [smul_smul]

/-- 带符号极大旗基本链在每个次数上都满足完整的交错边界
恒等式。所有内部面相互抵消，余下的外部面则按
前一定理重新编号。 -/
theorem barycentricFundamentalBoundaryIdentity (n : ℕ) :
    _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.subdividedSimplexFundamentalChain (n + 1) ≫
        ((SimplexCategory.sd.{0}.obj (SimplexCategory.mk (n + 1))).chainComplex
          (AddCommGrpCat.of ℤ)).d (n + 1) n =
      _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.subdividedSimplexAlternatingFaceChain n := by
  rw [_root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.subdividedSimplexFundamentalChain_boundary_eq_outer n]
  exact barycentricOuterFaceIdentity n

/-- 将边界恒等式转移到由左 Kan 延拓给出的标准单纯形上。 -/
theorem subdividedStandardSimplexFundamentalChain_boundary (n : ℕ) :
    _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.subdividedStandardSimplexFundamentalChain (n + 1) ≫
        ((SSet.sd.obj (Δ[n + 1] : SSet.{0})).chainComplex
          (AddCommGrpCat.of ℤ)).d (n + 1) n =
      _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.subdividedStandardSimplexAlternatingFaceChain n := by
  let F := SSet.chainComplexMap
    (SSet.stdSimplex.sdIso.inv.app (SimplexCategory.mk (n + 1)))
    (AddCommGrpCat.of ℤ)
  change (_root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.subdividedSimplexFundamentalChain (n + 1) ≫ F.f (n + 1)) ≫ _ = _
  have hcomm := F.comm (n + 1) n
  have hpre := congrArg
    (fun k ↦ _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.subdividedSimplexFundamentalChain (n + 1) ≫ k) hcomm
  calc
    _ = _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.subdividedSimplexFundamentalChain (n + 1) ≫
        (F.f (n + 1) ≫ _) := Category.assoc _ _ _
    _ = _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.subdividedSimplexFundamentalChain (n + 1) ≫
        (_ ≫ F.f n) := hpre
    _ = (_root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.subdividedSimplexFundamentalChain (n + 1) ≫
        ((SimplexCategory.sd.{0}.obj (SimplexCategory.mk (n + 1))).chainComplex
          (AddCommGrpCat.of ℤ)).d (n + 1) n) ≫ F.f n := (Category.assoc _ _ _).symm
    _ = _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.subdividedSimplexAlternatingFaceChain n ≫ F.f n := by
      rw [barycentricFundamentalBoundaryIdentity n]
    _ = _ := by
      rw [_root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.subdividedSimplexAlternatingFaceChain, Preadditive.sum_comp]
      simp only [Preadditive.zsmul_comp, Category.assoc]
      rw [_root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.subdividedStandardSimplexAlternatingFaceChain]
      apply Finset.sum_congr rfl
      intro i hi
      rw [_root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.subdividedStandardSimplexFundamentalChain, Category.assoc,
        _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.subdividedStandardSimplexFace_naturality]

/-- 任意单纯形的细分链具有预期的交错边界。 -/
theorem barycentricSubdivisionSimplexChain_boundary
    (X : SSet.{0}) (n : ℕ)
    (x : X.obj (Opposite.op (SimplexCategory.mk (n + 1)))) :
    _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.barycentricSubdivisionSimplexChain X (n + 1) x ≫
        ((SSet.sd.obj X).chainComplex (AddCommGrpCat.of ℤ)).d (n + 1) n =
      _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.barycentricSubdivisionAlternatingFaceChain X n x := by
  let F := SSet.chainComplexMap (SSet.sd.map (SSet.yonedaEquiv.symm x))
    (AddCommGrpCat.of ℤ)
  change (_root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.subdividedStandardSimplexFundamentalChain (n + 1) ≫ F.f (n + 1)) ≫
    _ = _
  have hcomm := F.comm (n + 1) n
  have hpre := congrArg
    (fun k ↦ _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.subdividedStandardSimplexFundamentalChain (n + 1) ≫ k) hcomm
  calc
    _ = _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.subdividedStandardSimplexFundamentalChain (n + 1) ≫
        (F.f (n + 1) ≫ _) := Category.assoc _ _ _
    _ = _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.subdividedStandardSimplexFundamentalChain (n + 1) ≫
        (_ ≫ F.f n) := hpre
    _ = (_root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.subdividedStandardSimplexFundamentalChain (n + 1) ≫
        ((SSet.sd.obj (Δ[n + 1] : SSet.{0})).chainComplex
          (AddCommGrpCat.of ℤ)).d (n + 1) n) ≫ F.f n := (Category.assoc _ _ _).symm
    _ = _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.subdividedStandardSimplexAlternatingFaceChain n ≫ F.f n := by
      rw [subdividedStandardSimplexFundamentalChain_boundary n]
    _ = _ := by
      rw [_root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.subdividedStandardSimplexAlternatingFaceChain, Preadditive.sum_comp]
      simp only [Preadditive.zsmul_comp, Category.assoc]
      rw [_root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.barycentricSubdivisionAlternatingFaceChain]
      apply Finset.sum_congr rfl
      intro i hi
      rw [_root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.barycentricSubdivisionSimplexChain]
      apply congrArg (fun k ↦ ((-1 : ℤ) ^ i.val) • k)
      rw [_root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.subdividedFace_then_simplex_naturality]

/-- 重心细分的逐次分量与微分可交换。 -/
theorem barycentricSubdivisionComponent_comp_d (X : SSet.{0}) (n : ℕ) :
    _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.barycentricSubdivisionComponent X (n + 1) ≫
        ((SSet.sd.obj X).chainComplex (AddCommGrpCat.of ℤ)).d (n + 1) n =
      (X.chainComplex (AddCommGrpCat.of ℤ)).d (n + 1) n ≫
        _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.barycentricSubdivisionComponent X n := by
  apply X.chainComplex_hom_ext
  intro x
  rw [← Category.assoc, _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.iota_barycentricSubdivisionComponent,
    barycentricSubdivisionSimplexChain_boundary]
  rw [← Category.assoc, SSet.ιChainComplex_d, Preadditive.sum_comp]
  simp only [Preadditive.zsmul_comp, _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.iota_barycentricSubdivisionComponent]
  rfl

/-- 无须附加假设的自然重心细分链态射。 -/
noncomputable def barycentricSubdivisionChainMapCanonical (X : SSet.{0}) :
    X.chainComplex (AddCommGrpCat.of ℤ) ⟶
      (SSet.sd.obj X).chainComplex (AddCommGrpCat.of ℤ) :=
  ChainComplex.ofHom (_root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.barycentricSubdivisionComponent X)
    (barycentricSubdivisionComponent_comp_d X)

@[simp]
theorem barycentricSubdivisionChainMapCanonical_f
    (X : SSet.{0}) (n : ℕ) :
    (barycentricSubdivisionChainMapCanonical X).f n =
      _root_.OAI.AlgebraicTopology.Singular.SubdivisionBarycentricAllDegrees.barycentricSubdivisionComponent X n :=
  rfl

end
end

end
end

end OAI.AlgebraicTopology.Singular.SubdivisionBarycentricOuterFaces
