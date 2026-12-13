/-
Copyright 2025 The Formal Conjectures Authors.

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
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
import Mathlib.RingTheory.MvPolynomial.Homogeneous

import HodgeConjecture.Mathlib.CategoryTheory.ConcreteCategory.Notation
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper

namespace OAI.AlgebraicGeometry.Foundations.ProjectiveSpaceIs

open _root_.AlgebraicGeometry

/-!
# 射影空间与显式射影表示

本文件通过从 `Proj` 拉回来构造概形上的射影空间，证明当
齐次坐标只有有限多个时，其结构态射是固有的，并将到有限维
射影空间的闭嵌入封装为显式射影表示。

最初的射影空间构造已通过以下拉取请求贡献给 Mathlib，详见
[`mathlib4` 拉取请求 #26061](https://github.com/leanprover-community/mathlib4/pull/26061)。
-/

section

-- 本文件的内容将在 #26061 合并后纳入 mathlib。

universe u v
open _root_.CategoryTheory Limits _root_.MvPolynomial _root_.OAI.AlgebraicGeometry.Foundations.ProjectiveSpaceIs

variable (n : Type v) (S : Scheme.{max u v})

local notation "ℤ[" n "]" => homogeneousSubmodule n ℤ
local notation3 "ℤ[" n "].{" u "," v "}" => homogeneousSubmodule n (ULift.{max u v} ℤ)

attribute [local instance] MvPolynomial.gradedAlgebra

/-- 设 `S` 为概形，`n` 为齐次坐标的指标集。这里给出
`S` 上的射影空间，它是以 `S` 为新基底对 `Proj(ℤ[x_i | i ∈ n])` 作基变换的结果，其中每个变量的次数
均为一。当 `n = Fin (d+1)` 时，这就是通常的 `d` 维射影空间 `ℙ^d_S`。 -/
noncomputable def ProjectiveSpace : Scheme.{max u v} :=
  pullback (terminal.from S) (terminal.from (Proj ℤ[n].{u, v}))

/-- `ℙ(n; S)` 是 `S` 上以 `n` 为齐次坐标指标集的射影空间。 -/
scoped [AlgebraicGeometry] notation "ℙ("n"; "S")" => _root_.OAI.AlgebraicGeometry.Foundations.ProjectiveSpaceIs.ProjectiveSpace n S

namespace ProjectiveSpace

/-- 设 `R` 为交换环，`n` 为多项式变量的指标集，每个变量的次数均设为
一。`R[x_i | i ∈ n]` 的零次齐次子环与 `R` 同构。该同构
取多项式的常数项系数，其逆为常数多项式的包含映射。 -/
noncomputable def degreeZeroEquiv (R : Type*) [CommRing R] :
    homogeneousSubmodule n R 0 ≃+* R where
  toFun f := f.1.coeff 0
  invFun r := ⟨C r, isHomogeneous_C n r⟩
  left_inv f := Subtype.ext (totalDegree_eq_zero_iff_eq_C.mp
    ((totalDegree_zero_iff_isHomogeneous n).mpr f.2)).symm
  right_inv r := coeff_zero_C r
  map_mul' x y := by
    have hx := totalDegree_eq_zero_iff_eq_C.mp
      ((totalDegree_zero_iff_isHomogeneous n).mpr x.2)
    have hy := totalDegree_eq_zero_iff_eq_C.mp
      ((totalDegree_zero_iff_isHomogeneous n).mpr y.2)
    change (x.1 * y.1).coeff 0 = x.1.coeff 0 * y.1.coeff 0
    rw [hx, hy, ← map_mul, coeff_zero_C, coeff_zero_C, coeff_zero_C]
  map_add' _ _ := rfl

/-- 有限多元多项式环是其零次齐次子环上的
有限型代数。 -/
noncomputable instance degreeZeroFiniteType [Finite n] (R : Type*) [CommRing R] :
    Algebra.FiniteType (homogeneousSubmodule n R 0) (MvPolynomial n R) := by
  rw [← RingHom.finiteType_algebraMap]
  have hC : (C : R →+* MvPolynomial n R).FiniteType := by
    rw [← MvPolynomial.algebraMap_eq]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have he : (degreeZeroEquiv n R).toRingHom.FiniteType :=
    RingHom.FiniteType.of_surjective _ (degreeZeroEquiv n R).surjective
  have h := hC.comp he
  convert h using 1
  exact RingHom.ext fun x ↦ totalDegree_eq_zero_iff_eq_C.mp
    ((totalDegree_zero_iff_isHomogeneous n).mpr x.2)

/-- 具有有限多个齐次坐标的射影空间在终概形上
是固有的。 -/
noncomputable instance terminalProjProper [Finite n] :
    IsProper (terminal.from (Proj ℤ[n].{u, v})) := by
  have hterminal : IsTerminal (Spec ↧(ℤ[n].{u, v} 0)) :=
    IsTerminal.ofIso specULiftZIsTerminal
      (Scheme.Spec.mapIso
        (degreeZeroEquiv n (ULift.{max u v} ℤ)).toCommRingCatIso.op)
  have := isIso_of_isTerminal hterminal terminalIsTerminal (terminal.from _)
  rw [← terminal.comp_from (Proj.toSpecZero ℤ[n].{u, v}),
    MorphismProperty.cancel_right_of_respectsIso (P := @IsProper)]
  infer_instance

/-- 设 `S` 为概形，`n` 为齐次坐标的指标集。这里给出结构
态射 `ℙ(n; S) → S`，即 `Proj(ℤ[x_i | i ∈ n])` 经基变换后到 `S` 的投影。 -/
noncomputable def toBase : ℙ(n; S) ⟶ S :=
  pullback.fst (terminal.from S) (terminal.from (Proj ℤ[n].{u, v}))

/-- 有限维射影空间在其基概形上是固有的。 -/
noncomputable instance toBaseProper [Finite n] : IsProper (toBase n S) := by
  change IsProper (pullback.fst (terminal.from S) (terminal.from (Proj ℤ[n].{u, v})))
  infer_instance

universe w

variable {X T : Scheme.{w}}

/-- 设 `f : X → T` 为概形态射。一个射影表示由一个自然数
`d` 和一个闭浸入 `i : X → ℙ^d_T` 组成，要求 `i` 与投影
`ℙ^d_T → T` 的复合为 `f`。 -/
structure Presentation (f : X ⟶ T) where
  /-- 环境射影空间的维数。 -/
  ambientDimension : ℕ
  /-- 到射影空间的闭嵌入。 -/
  immersion : X ⟶ ℙ(Fin (ambientDimension + 1); T)
  [isClosedImmersion : IsClosedImmersion immersion]
  /-- 该嵌入是基概形上的态射。 -/
  immersion_toBase :
    immersion ≫ toBase (Fin (ambientDimension + 1)) T = f

end ProjectiveSpace

section

open _root_.OAI.AlgebraicGeometry.Foundations.ProjectiveSpaceIs.ProjectiveSpace

universe w

variable {X T : Scheme.{w}}

/-- 这里称概形态射 `f : X → T` 为射影态射，是指存在自然数 `d` 和
闭浸入 `X → ℙ^d_T`，使之与到 `T` 的投影复合后等于 `f`。 -/
class IsProjective (f : X ⟶ T) : Prop where
  /-- 存在有限维射影表示。 -/
  nonempty_presentation : Nonempty (_root_.OAI.AlgebraicGeometry.Foundations.ProjectiveSpaceIs.ProjectiveSpace.Presentation f)

/-- 在显式表示意义下的射影态射是固有的。 -/
instance IsProjective.isProper {f : X ⟶ T} [h : IsProjective f] : IsProper f := by
  obtain ⟨P⟩ := h.nonempty_presentation
  let : IsClosedImmersion P.immersion := P.isClosedImmersion
  have hcomp : IsProper
      (P.immersion ≫ _root_.OAI.AlgebraicGeometry.Foundations.ProjectiveSpaceIs.ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) T) := by
    infer_instance
  rwa [P.immersion_toBase] at hcomp

end

end

end OAI.AlgebraicGeometry.Foundations.ProjectiveSpaceIs
