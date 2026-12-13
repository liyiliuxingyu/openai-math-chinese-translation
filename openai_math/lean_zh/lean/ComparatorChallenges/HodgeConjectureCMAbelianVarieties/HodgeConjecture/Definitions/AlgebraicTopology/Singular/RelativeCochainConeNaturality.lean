/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.RelativeCochainCone
import HodgeConjecture.Lemmas.Algebra.Homology.LinearDualNaturality
import HodgeConjecture.Lemmas.Algebra.Homology.DerivedCategory.MappingCoconeShortExactNaturality

namespace OAI.AlgebraicTopology.Singular.RelativeCochainConeNaturality

/-! # 相对上链与映射锥的典范自然比较

由短正合列得到的显式提升在取同调之前就具有自然性。

提升取正号，为 `(inclusion, 0)`。Mathlib 中映射锥的连接态射是第一投影的相反映射。
下面给出二者的复合。

这一比较与通过补全三角态射构造的 `relativeCochainConeCohomologyEquiv` 一致，
这一点由单独的比较定理给出。
-/

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits

universe u

section
section

variable (R : Type u) [CommRing R]

/-- 设 `R` 为交换环，`(X, A)` 为拓扑空间对，其中 `A` 嵌入 `X`。这里
将 `H^n(C^*(X, A; R))` 与 `H^{n-1}(Cone(C^*(X; R) → C^*(A; R)))` 等同。取映射锥之前，
先将各复形补零延拓到所有整数次数。比较所用的映射
以 `(inclusion, 0)` 为分量，从而确定了符号。 -/
def relativeDualCochainHomologyIsoCone (X : TopPair.{u}) (n : ℕ) :
    (_root_.OAI.AlgebraicTopology.Singular.RelativeCochainCone.relativeDualCochainShortComplexInt R X).X₁.homology (n : ℤ) ≅
      (CochainComplex.mappingCone (_root_.OAI.AlgebraicTopology.Singular.RelativeCochainCone.relativeCochainRestrictionInt R X)).homology
        ((n : ℤ) - 1) :=
  _root_.OAI.Algebra.Homology.CoconeShortExactNaturality.CochainComplex.mappingCocone.shortExactHomologyIsoCone
    (_root_.OAI.AlgebraicTopology.Singular.RelativeCochainCone.relativeDualCochainShortComplexInt R X)
    (_root_.OAI.AlgebraicTopology.Singular.RelativeCochainG.relativeDualCochainShortComplexInt_shortExact R X) ((n : ℤ) - 1) n (by omega)

/-- 设 `R` 为交换环，`(X, A)` 为拓扑空间对，其中 `A` 嵌入 `X`。
将相对上链复形补零延拓到负整数次数不会改变其 `n` 次
上同调。这里给出由此得到的该上同调与相对奇异上同调
`H^n(X, A; R)` 之间的线性等价。 -/
def relativeDualCochainCohomologyEquiv (X : TopPair.{u}) (n : ℕ) :
    (_root_.OAI.AlgebraicTopology.Singular.RelativeCochainCone.relativeDualCochainShortComplexInt R X).X₁.homology (n : ℤ) ≃ₗ[R]
      _root_.OAI.AlgebraicTopology.Singular.Cohomology.RelativeCohomology R X n :=
  ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.RelativeCochainComplex R X).extendHomologyIso
    ComplexShape.embeddingUpNat (j := n) (j' := (n : ℤ)) rfl).toLinearEquiv

/-- 设 `R` 为交换环，`(X, A)` 为拓扑空间对，其中 `A` 嵌入 `X`。这个
线性等价将 `H^{n-1}(Cone(C^*(X; R) → C^*(A; R)))` 与相对奇异
上同调 `H^n(X, A; R)` 等同。它是由相对上链的包含映射加上取零的锥的第二分量
所诱导的上同调映射的逆。 -/
def relativeCochainConeCohomologyEquivCanonical (X : TopPair.{u}) (n : ℕ) :
    (CochainComplex.mappingCone (_root_.OAI.AlgebraicTopology.Singular.RelativeCochainCone.relativeCochainRestrictionInt R X)).homology
        ((n : ℤ) - 1) ≃ₗ[R] _root_.OAI.AlgebraicTopology.Singular.Cohomology.RelativeCohomology R X n :=
  (relativeDualCochainHomologyIsoCone R X n).symm.toLinearEquiv.trans
    (relativeDualCochainCohomologyEquiv R X n)

end
end

end

end OAI.AlgebraicTopology.Singular.RelativeCochainConeNaturality
