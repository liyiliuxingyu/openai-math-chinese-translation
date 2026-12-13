/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import HodgeConjecture.Definitions.AlgebraicTopology.Singular.RelativeCochainConeNaturality

namespace OAI.AlgebraicTopology.Singular.RelativeCochainIntMap

/-!
# 相对上链与映射锥之间的典范自然比较

以下引理涉及此模块中的定义，见
`HodgeConjecture.Definitions.AlgebraicTopology.Singular.RelativeCochainConeNaturality`。
-/

/-! ### 仅用于证明的构造 -/

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits

universe u

section
section

variable (R : Type u) [CommRing R]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- 设 `R` 为交换环，`f : (X,A) → (Y,B)` 为拓扑空间对之间的连续映射。
奇异上链的拉回给出从序列 `C^•(Y,B;R) → C^•(Y;R) →
C^•(B;R)` 到 `(X,A)` 的相应序列的映射。相对上链是商链复形的 `R` 线性对偶，
这些复形都以非负整数为指标。 -/
def relativeDualCochainShortComplexNatMap {X Y : TopPair.{u}} (f : X ⟶ Y) :
    _root_.OAI.AlgebraicTopology.Singular.RelativeCochainCone.relativeDualCochainShortComplexNat R Y ⟶ _root_.OAI.AlgebraicTopology.Singular.RelativeCochainCone.relativeDualCochainShortComplexNat R X where
  τ₁ := _root_.OAI.Algebra.Homology.LinearDual.HomologicalComplex.linearDualMap ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainFunctor R).map f)
  τ₂ := _root_.OAI.Algebra.Homology.LinearDual.HomologicalComplex.linearDualMap ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.chainPairFunctor R).map f).right
  τ₃ := _root_.OAI.Algebra.Homology.LinearDual.HomologicalComplex.linearDualMap ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.chainPairFunctor R).map f).left
  comm₁₂ := by
    change _root_.OAI.Algebra.Homology.LinearDual.HomologicalComplex.linearDualMap ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainFunctor R).map f) ≫
        _root_.OAI.Algebra.Homology.LinearDual.HomologicalComplex.linearDualMap (_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainProjection R X) =
      _root_.OAI.Algebra.Homology.LinearDual.HomologicalComplex.linearDualMap (_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainProjection R Y) ≫
        _root_.OAI.Algebra.Homology.LinearDual.HomologicalComplex.linearDualMap ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.chainPairFunctor R).map f).right
    rw [← _root_.OAI.Algebra.Homology.LinearDual.HomologicalComplex.linearDualMap_comp, ← _root_.OAI.Algebra.Homology.LinearDual.HomologicalComplex.linearDualMap_comp]
    exact congrArg _root_.OAI.Algebra.Homology.LinearDual.HomologicalComplex.linearDualMap
      ((coker.π (C := _root_.OAI.AlgebraicTopology.Singular.Cohomology.ChainCategory R)).naturality ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.chainPairFunctor R).map f)).symm
  comm₂₃ := by
    change _root_.OAI.Algebra.Homology.LinearDual.HomologicalComplex.linearDualMap ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.chainPairFunctor R).map f).right ≫
        _root_.OAI.Algebra.Homology.LinearDual.HomologicalComplex.linearDualMap ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.chainPairFunctor R).obj X).hom =
      _root_.OAI.Algebra.Homology.LinearDual.HomologicalComplex.linearDualMap ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.chainPairFunctor R).obj Y).hom ≫
        _root_.OAI.Algebra.Homology.LinearDual.HomologicalComplex.linearDualMap ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.chainPairFunctor R).map f).left
    rw [← _root_.OAI.Algebra.Homology.LinearDual.HomologicalComplex.linearDualMap_comp, ← _root_.OAI.Algebra.Homology.LinearDual.HomologicalComplex.linearDualMap_comp]
    exact congrArg _root_.OAI.Algebra.Homology.LinearDual.HomologicalComplex.linearDualMap ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.chainPairFunctor R).map f).w.symm

/-- 设 `R` 为交换环，`f : (X,A) → (Y,B)` 为拓扑空间对之间的连续映射。
这是从序列 `C^•(Y,B;R) → C^•(Y;R) → C^•(B;R)` 到序列
`C^•(X,A;R) → C^•(X;R) → C^•(A;R)` 的拉回映射，其中所有奇异上链复形
均已通过补零延拓至负次数。 -/
def relativeDualCochainShortComplexIntMap {X Y : TopPair.{u}} (f : X ⟶ Y) :
    _root_.OAI.AlgebraicTopology.Singular.RelativeCochainCone.relativeDualCochainShortComplexInt R Y ⟶ _root_.OAI.AlgebraicTopology.Singular.RelativeCochainCone.relativeDualCochainShortComplexInt R X :=
  ((ComplexShape.embeddingUpNat.extendFunctor (ModuleCat R)).mapShortComplex).map
    (relativeDualCochainShortComplexNatMap R f)

/-- 设 `R` 为交换环，`f : (X,A) → (Y,B)` 为拓扑空间对之间的连续映射。
上链映射 `Cone(C^•(Y;R) → C^•(B;R)) → Cone(C^•(X;R) → C^•(A;R))` 由
环境空间与子空间上的拉回诱导。构造映射锥之前，先将各复形
通过补零延拓至负次数。 -/
def relativeCochainConeMap {X Y : TopPair.{u}} (f : X ⟶ Y) :
    CochainComplex.mappingCone (_root_.OAI.AlgebraicTopology.Singular.RelativeCochainCone.relativeCochainRestrictionInt R Y) ⟶
      CochainComplex.mappingCone (_root_.OAI.AlgebraicTopology.Singular.RelativeCochainCone.relativeCochainRestrictionInt R X) :=
  CochainComplex.mappingCone.map _ _
    (relativeDualCochainShortComplexIntMap R f).τ₂
    (relativeDualCochainShortComplexIntMap R f).τ₃
    (relativeDualCochainShortComplexIntMap R f).comm₂₃.symm

end
end

end

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits

universe u

section
section

variable (R : Type u) [CommRing R]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- 从相对链的对偶到映射锥的典范比较映射具有自然性。 -/
@[reassoc]
lemma relativeDualCochainHomologyIsoCone_naturality {X Y : TopPair.{u}} (f : X ⟶ Y) (n : ℕ) :
    HomologicalComplex.homologyMap (relativeDualCochainShortComplexIntMap R f).τ₁ n ≫
      (_root_.OAI.AlgebraicTopology.Singular.RelativeCochainConeNaturality.relativeDualCochainHomologyIsoCone R X n).hom =
    (_root_.OAI.AlgebraicTopology.Singular.RelativeCochainConeNaturality.relativeDualCochainHomologyIsoCone R Y n).hom ≫
      HomologicalComplex.homologyMap (relativeCochainConeMap R f) ((n : ℤ) - 1) :=
  _root_.OAI.Algebra.Homology.DerivedCategoryConeNaturality.CochainComplex.mappingCocone.shortExactHomologyIsoCone_naturality
    (relativeDualCochainShortComplexIntMap R f)
    (_root_.OAI.AlgebraicTopology.Singular.RelativeCochainG.relativeDualCochainShortComplexInt_shortExact R Y)
    (_root_.OAI.AlgebraicTopology.Singular.RelativeCochainG.relativeDualCochainShortComplexInt_shortExact R X) ((n : ℤ) - 1) n (by omega)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- 延拓到整数次数和应用泛系数同构都保持
相对拉回映射。 -/
lemma relativeDualCochainCohomologyEquiv_naturality {X Y : TopPair.{u}} (f : X ⟶ Y) (n : ℕ)
    (a : (_root_.OAI.AlgebraicTopology.Singular.RelativeCochainCone.relativeDualCochainShortComplexInt R Y).X₁.homology (n : ℤ)) :
    _root_.OAI.AlgebraicTopology.Singular.RelativeCochainConeNaturality.relativeDualCochainCohomologyEquiv R X n
        (HomologicalComplex.homologyMap (relativeDualCochainShortComplexIntMap R f).τ₁ n a) =
      _root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeCohomologyMap R n f (_root_.OAI.AlgebraicTopology.Singular.RelativeCochainConeNaturality.relativeDualCochainCohomologyEquiv R Y n a) :=
  ConcreteCategory.congr_hom (HomologicalComplex.extendHomologyIso_hom_naturality
    (_root_.OAI.Algebra.Homology.LinearDual.HomologicalComplex.linearDualMap ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainFunctor R).map f))
    ComplexShape.embeddingUpNat (j := n) (j' := (n : ℤ)) rfl) a

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- 限制映射锥的典范比较映射使空间对映射诱导的作用
与相对上同调的拉回相对应。 -/
lemma relativeCochainConeCohomologyEquivCanonical_naturality
    {X Y : TopPair.{u}} (f : X ⟶ Y) (n : ℕ)
    (a : (CochainComplex.mappingCone (_root_.OAI.AlgebraicTopology.Singular.RelativeCochainCone.relativeCochainRestrictionInt R Y)).homology
      ((n : ℤ) - 1)) :
    _root_.OAI.AlgebraicTopology.Singular.RelativeCochainConeNaturality.relativeCochainConeCohomologyEquivCanonical R X n
        (HomologicalComplex.homologyMap (relativeCochainConeMap R f) ((n : ℤ) - 1) a) =
      _root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeCohomologyMap R n f (_root_.OAI.AlgebraicTopology.Singular.RelativeCochainConeNaturality.relativeCochainConeCohomologyEquivCanonical R Y n a) := by
  obtain ⟨b, rfl⟩ := (_root_.OAI.AlgebraicTopology.Singular.RelativeCochainConeNaturality.relativeDualCochainHomologyIsoCone R Y n).toLinearEquiv.surjective a
  change _root_.OAI.AlgebraicTopology.Singular.RelativeCochainConeNaturality.relativeCochainConeCohomologyEquivCanonical R X n
      (HomologicalComplex.homologyMap (relativeCochainConeMap R f) ((n : ℤ) - 1)
        ((_root_.OAI.AlgebraicTopology.Singular.RelativeCochainConeNaturality.relativeDualCochainHomologyIsoCone R Y n).hom b)) =
    _root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeCohomologyMap R n f (_root_.OAI.AlgebraicTopology.Singular.RelativeCochainConeNaturality.relativeCochainConeCohomologyEquivCanonical R Y n
      ((_root_.OAI.AlgebraicTopology.Singular.RelativeCochainConeNaturality.relativeDualCochainHomologyIsoCone R Y n).hom b))
  have h := ConcreteCategory.congr_hom (relativeDualCochainHomologyIsoCone_naturality R f n) b
  change (_root_.OAI.AlgebraicTopology.Singular.RelativeCochainConeNaturality.relativeDualCochainHomologyIsoCone R X n).hom
      (HomologicalComplex.homologyMap (relativeDualCochainShortComplexIntMap R f).τ₁ n b) =
    HomologicalComplex.homologyMap (relativeCochainConeMap R f) ((n : ℤ) - 1)
      ((_root_.OAI.AlgebraicTopology.Singular.RelativeCochainConeNaturality.relativeDualCochainHomologyIsoCone R Y n).hom b) at h
  rw [← h]
  change _root_.OAI.AlgebraicTopology.Singular.RelativeCochainConeNaturality.relativeDualCochainCohomologyEquiv R X n
      ((_root_.OAI.AlgebraicTopology.Singular.RelativeCochainConeNaturality.relativeDualCochainHomologyIsoCone R X n).toLinearEquiv.symm
        ((_root_.OAI.AlgebraicTopology.Singular.RelativeCochainConeNaturality.relativeDualCochainHomologyIsoCone R X n).toLinearEquiv _)) =
    _root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeCohomologyMap R n f (_root_.OAI.AlgebraicTopology.Singular.RelativeCochainConeNaturality.relativeDualCochainCohomologyEquiv R Y n
      ((_root_.OAI.AlgebraicTopology.Singular.RelativeCochainConeNaturality.relativeDualCochainHomologyIsoCone R Y n).toLinearEquiv.symm
        ((_root_.OAI.AlgebraicTopology.Singular.RelativeCochainConeNaturality.relativeDualCochainHomologyIsoCone R Y n).toLinearEquiv b)))
  simp only [LinearEquiv.symm_apply_apply]
  exact relativeDualCochainCohomologyEquiv_naturality R f n b

end
end

end

end OAI.AlgebraicTopology.Singular.RelativeCochainIntMap
