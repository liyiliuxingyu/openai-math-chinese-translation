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
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.RingTheory.Kaehler.Basic

namespace OAI.Algebra.DeRham.Basic

open _root_.Algebra

/-!
# 代数 de Rham 形式

相对微分 `p`-形式构成相对 Kähler 微分模的外幂 `⋀[A]^p Ω[A⁄R]`，
这里使用 Mathlib 中的 `exteriorPower` 和 `KaehlerDifferential` 构造该外幂。
由于 `⋀[A]^p M` 是 `ExteriorAlgebra A M` 的子模，各次形式都在同一个
代数 `ExtAlg R A = ⋀ Ω[A⁄R]` 中，因而只需在这个代数上统一构造一次
外微分。

## 外微分

外微分是一次的奇 `R`-导子 `d`，它定义在 `⋀ Ω[A⁄R]` 上，并延拓了
泛导子 `A → Ω[A⁄R]`。其构造利用了泛性质，将奇导子
编码为取值于辅助平方零扩张环的代数同态 `x ↦ (x, d x)`。该环记作 `Sq R A`，
其加法群为 `⋀ Ω[A⁄R] × ⋀ Ω[A⁄R]`，乘法 `(x, u) * (y, v) = (x * y, involute x *
v + u * y)` 编码了分次 Leibniz 法则。这里 `involute` 是分次对合，因此
等式 `involute x = (-1) ^ p * x` 对任意 `p` 次形式成立，由上述乘法读出的法则
就是通常的 `d (x * y) = d x * y + (-1) ^ p * x * d y`。

赋予 `Sq R A` 扭曲的 `A`-代数结构 `a ↦ (a, d a)` 后，上述代数同态就成为
`A`-代数同态，因而可以分两步构造。

* 将 `Ω[A⁄R]` 的泛性质应用于导子 `a ↦ (d a, 0)`，得到
  `A`-线性映射 `phi : Ω[A⁄R] → Sq R A`，其形式为 `ω ↦ (ω, d ω)`。
* 将外代数的泛性质应用于 `phi`，得到 `deRhamHom`，而 `d` 就是
  它的第二分量 `extDeriv`。

随后对外代数作归纳，即可证明恒等式 `d ∘ d = 0`、分次 Leibniz 法则以及 `d`
使次数增加一这一事实。

## 主要定义

* `Algebra.DeRham.Form R A p` 表示微分 `p`-形式，即 `⋀[A]^p Ω[A⁄R]`。
* `Algebra.DeRham.differential` 是外微分 `Form R A p →ₗ[R] Form R A (p + 1)`。
* `Algebra.DeRham.mk R A p a₀ v` 是微分形式 `a₀ * d v₀ ∧ ... ∧ d vₚ₋₁`。这些形式张成 `Form R A p`，
  这里的张成取在 `R` 上，见 `Algebra.DeRham.span_mk`。
* `Algebra.DeRham.map` 给出沿 `R`-代数同态的函子性。
-/

noncomputable section

universe u

section
section

open CliffordAlgebra (involute involute_ι)
open TrivSqZeroExt (fst snd)

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]

/-- 设 `R` 为交换环，`A` 为交换 `R`-代数。这里给出 Kähler 微分模的外代数
`⋀_A Ω_{A/R}`。它的 `p` 次齐次部分是相对微分
`p`-形式模，由形如 `a₀ da₁ ∧ ⋯ ∧ daₚ` 的元素生成。 -/
abbrev ExtAlg : Type u := ExteriorAlgebra A Ω[A⁄R]

variable {R A}

/-- 单个微分与每个齐次因子满足分次反交换关系，整体上可以表述为
将它移过另一因子时，需对该因子施加分次对合。 -/

lemma ι_mul_eq_involute_mul_ι (m : Ω[A⁄R]) (y : ExtAlg R A) :
    ExteriorAlgebra.ι A m * y = involute y * ExteriorAlgebra.ι A m := by

  induction y using ExteriorAlgebra.induction with
  | algebraMap a => rw [AlgHom.commutes, Algebra.commutes]
  | ι n =>
      rw [involute_ι, neg_mul, eq_neg_iff_add_eq_zero]
      exact ExteriorAlgebra.ι_add_mul_swap m n
  | mul y z hy hz => rw [← mul_assoc, hy, mul_assoc, hz, ← mul_assoc, map_mul]
  | add y z hy hz => rw [mul_add, hy, hz, map_add, add_mul]

variable (R A)

/-- 外代数的平方零扩张，其乘法为
`(x, u) * (y, v) = (x * y, involute x * v + u * y)`，编码了分次 Leibniz 法则。
在隐式参数中展开此类型别名，以便直接使用 Mathlib 的投影，但在类型类
实例合成时保持其不透明，以区分扭曲的环作用与标量作用。 -/
@[implicit_reducible] def Sq : Type u := TrivSqZeroExt (ExtAlg R A) (ExtAlg R A)

namespace Sq

instance instRing : Ring (_root_.OAI.Algebra.DeRham.Basic.Sq R A) := by
  -- 仅扭曲左作用。这些实例只在构造该环时局部使用。
  letI : SMul (_root_.OAI.Algebra.DeRham.Basic.ExtAlg R A) (_root_.OAI.Algebra.DeRham.Basic.ExtAlg R A) := ⟨fun x v => involute x * v⟩
  letI : Module (_root_.OAI.Algebra.DeRham.Basic.ExtAlg R A) (_root_.OAI.Algebra.DeRham.Basic.ExtAlg R A) :=
    Module.compHom (_root_.OAI.Algebra.DeRham.Basic.ExtAlg R A) (involute (R := A) (M := Ω[A⁄R])).toRingHom
  letI : SMulCommClass (_root_.OAI.Algebra.DeRham.Basic.ExtAlg R A) (_root_.OAI.Algebra.DeRham.Basic.ExtAlg R A)ᵐᵒᵖ (_root_.OAI.Algebra.DeRham.Basic.ExtAlg R A) :=
    ⟨fun x y u => (mul_assoc (involute x) u y.unop).symm⟩
  exact inferInstanceAs (Ring (TrivSqZeroExt (_root_.OAI.Algebra.DeRham.Basic.ExtAlg R A) (_root_.OAI.Algebra.DeRham.Basic.ExtAlg R A)))

variable {R A}

@[simp] lemma fst_add (s t : _root_.OAI.Algebra.DeRham.Basic.Sq R A) : fst (s + t) = fst s + fst t := rfl

@[simp] lemma snd_add (s t : _root_.OAI.Algebra.DeRham.Basic.Sq R A) : snd (s + t) = snd s + snd t := rfl

@[simp] lemma fst_mul (s t : _root_.OAI.Algebra.DeRham.Basic.Sq R A) : fst (s * t) = fst s * fst t := rfl

@[simp] lemma fst_one : fst (1 : _root_.OAI.Algebra.DeRham.Basic.Sq R A) = 1 := rfl

@[simp] lemma snd_one : snd (1 : _root_.OAI.Algebra.DeRham.Basic.Sq R A) = 0 := rfl

@[simp] lemma snd_mul (s t : _root_.OAI.Algebra.DeRham.Basic.Sq R A) :
    snd (s * t) = involute (fst s) * snd t + snd s * fst t := rfl

end Sq

/-- 给定交换 `R`-代数 `A`，记 Kähler 微分模的外代数为 `E = ⋀_A Ω_{A/R}`。
环同态 `A → Sq R A = E × E` 将 `a` 映为 `(a,da)`，其中 `a` 的次数为零，
其微分的次数为一。这个同态定义了 `A`-代数结构，所作用的环为 `Sq`。 -/
def twist : A →+* _root_.OAI.Algebra.DeRham.Basic.Sq R A where
  toFun a := (algebraMap A (ExtAlg R A) a,
    ExteriorAlgebra.ι A (KaehlerDifferential.D R A a))
  map_one' := by apply TrivSqZeroExt.ext <;> simp
  map_mul' a b := by
    apply TrivSqZeroExt.ext
    · exact map_mul (algebraMap A (ExtAlg R A)) a b
    · change ExteriorAlgebra.ι A (KaehlerDifferential.D R A (a * b)) =
        involute (algebraMap A (ExtAlg R A) a) *
          ExteriorAlgebra.ι A (KaehlerDifferential.D R A b) +
        ExteriorAlgebra.ι A (KaehlerDifferential.D R A a) * algebraMap A (ExtAlg R A) b
      simp [Algebra.smul_def, Algebra.commutes (R := A) b (ExteriorAlgebra.ι A _)]
  map_zero' := by apply TrivSqZeroExt.ext <;> simp
  map_add' a b := by
    apply TrivSqZeroExt.ext
    · exact map_add (algebraMap A (ExtAlg R A)) a b
    · exact map_add ((ExteriorAlgebra.ι A).compDer (KaehlerDifferential.D R A)) a b

@[simp] lemma fst_twist (a : A) :
    fst (twist R A a) = algebraMap A (ExtAlg R A) a := rfl

@[simp] lemma snd_twist (a : A) :
    snd (twist R A a) = ExteriorAlgebra.ι A (KaehlerDifferential.D R A a) := rfl

lemma twist_commutes (a : A) (s : _root_.OAI.Algebra.DeRham.Basic.Sq R A) : twist R A a * s = s * twist R A a := by
  apply TrivSqZeroExt.ext
  · simpa using Algebra.commutes a (fst s)
  · simp only [_root_.OAI.Algebra.DeRham.Basic.Sq.snd_mul, fst_twist, snd_twist, AlgHom.commutes,
      ι_mul_eq_involute_mul_ι (KaehlerDifferential.D R A a) (fst s)]
    rw [Algebra.commutes a (snd s)]
    abel

-- 该标量作用包含 `d a`，因而不同于 `TrivSqZeroExt` 上逐分量定义的作用。
instance : Algebra A (_root_.OAI.Algebra.DeRham.Basic.Sq R A) := (twist R A).toAlgebra' (twist_commutes R A)

instance : Algebra R (_root_.OAI.Algebra.DeRham.Basic.Sq R A) :=
  ((twist R A).comp (algebraMap R A)).toAlgebra' fun _ s => twist_commutes R A _ s

instance : IsScalarTower R A (_root_.OAI.Algebra.DeRham.Basic.Sq R A) := .of_algebraMap_eq fun _ => rfl

namespace Sq

variable {R A}

@[simp] lemma fst_algebraMap (a : A) :
    fst (algebraMap A (_root_.OAI.Algebra.DeRham.Basic.Sq R A) a) = algebraMap A (_root_.OAI.Algebra.DeRham.Basic.ExtAlg R A) a := rfl

@[simp] lemma snd_algebraMap (a : A) :
    snd (algebraMap A (_root_.OAI.Algebra.DeRham.Basic.Sq R A) a) = ExteriorAlgebra.ι A (KaehlerDifferential.D R A a) := rfl

@[simp] lemma fst_smul (a : A) (s : _root_.OAI.Algebra.DeRham.Basic.Sq R A) : fst (a • s) = a • fst s := rfl

lemma snd_smul (a : A) (s : _root_.OAI.Algebra.DeRham.Basic.Sq R A) :
    snd (a • s) = a • snd s +
      ExteriorAlgebra.ι A (KaehlerDifferential.D R A a) * fst s := by
  simp [Algebra.smul_def, snd_mul, fst_algebraMap, snd_algebraMap, AlgHom.commutes]

@[simp] lemma fst_smul_base (r : R) (s : _root_.OAI.Algebra.DeRham.Basic.Sq R A) : fst (r • s) = r • fst s := rfl

@[simp] lemma snd_smul_base (r : R) (s : _root_.OAI.Algebra.DeRham.Basic.Sq R A) : snd (r • s) = r • snd s := by
  rw [← algebraMap_smul A r s, snd_smul, algebraMap_smul]
  simp

end Sq

namespace Sq

/-- 给定交换 `R`-代数 `A`，记 Kähler 微分模的外代数为 `E = ⋀_A Ω_{A/R}`。
考虑由 `A`-代数结构映射 `a ↦ (a,da)` 赋予 `Sq R A = E × E` 的代数结构，
此时第一投影 `(x,u) ↦ x` 是 `A`-代数同态。 -/
def fstAlgHom : _root_.OAI.Algebra.DeRham.Basic.Sq R A →ₐ[A] _root_.OAI.Algebra.DeRham.Basic.ExtAlg R A where
  toFun := fst
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp] lemma fstAlgHom_apply (s : _root_.OAI.Algebra.DeRham.Basic.Sq R A) : fstAlgHom R A s = fst s := rfl

/-- 给定交换 `R`-代数 `A`，记 Kähler 微分模的外代数为 `E = ⋀_A Ω_{A/R}`。
这里将第二投影 `(x,u) ↦ u` 视为从 `Sq R A = E × E` 出发的 `R`-线性
映射。 -/
def sndLinear : _root_.OAI.Algebra.DeRham.Basic.Sq R A →ₗ[R] _root_.OAI.Algebra.DeRham.Basic.ExtAlg R A where
  toFun := snd
  map_add' _ _ := rfl
  map_smul' := snd_smul_base

@[simp] lemma sndLinear_apply (s : _root_.OAI.Algebra.DeRham.Basic.Sq R A) : sndLinear R A s = snd s := rfl

end Sq

/-- 给定交换 `R`-代数 `A`，记 Kähler 微分模的外代数为 `E = ⋀_A Ω_{A/R}`。
这个 `R`-导子 `A → Sq R A = E × E` 将 `a` 映为 `(da,0)`。目标上的
`A`-作用由 `a ↦ (a,da)` 定义。 -/
def epsDerivation : Derivation R A (_root_.OAI.Algebra.DeRham.Basic.Sq R A) where
  toFun a := TrivSqZeroExt.inl (ExteriorAlgebra.ι A (KaehlerDifferential.D R A a))
  map_add' a b := by apply TrivSqZeroExt.ext <;> simp
  map_smul' r a := by apply TrivSqZeroExt.ext <;> simp
  map_one_eq_zero' := by apply TrivSqZeroExt.ext <;> simp
  leibniz' a b := by
    apply TrivSqZeroExt.ext
    · simp
    · simp [_root_.OAI.Algebra.DeRham.Basic.Sq.snd_smul, ExteriorAlgebra.ι_add_mul_swap]

/-- 给定交换 `R`-代数 `A`，记 Kähler 微分模的外代数为 `E = ⋀_A Ω_{A/R}`。
这个 `A`-线性映射 `Ω_{A/R} → Sq R A = E × E` 将 `da` 映为 `(da,0)`，其中目标上的
作用由 `a ↦ (a,da)` 给出。特别地，该映射将 `a db` 映为 `(a db,da ∧ db)`。 -/
def phi : Ω[A⁄R] →ₗ[A] _root_.OAI.Algebra.DeRham.Basic.Sq R A := (epsDerivation R A).liftKaehlerDifferential

@[simp] lemma phi_D (a : A) :
    phi R A (KaehlerDifferential.D R A a) =
      TrivSqZeroExt.inl (ExteriorAlgebra.ι A (KaehlerDifferential.D R A a)) :=
  (epsDerivation R A).liftKaehlerDifferential_comp_D a

/-- 要证明关于任意 Kähler 微分的命题，只需对恰当微分
`d a` 验证该命题，并证明它对零元成立且在加法与数乘下封闭。 -/
@[elab_as_elim]
lemma D_induction {motive : Ω[A⁄R] → Prop} (ω : Ω[A⁄R])
    (D : ∀ a : A, motive (KaehlerDifferential.D R A a)) (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (smul : ∀ (a : A) x, motive x → motive (a • x)) : motive ω := by
  have hω : ω ∈ Submodule.span A (Set.range (KaehlerDifferential.D R A)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  induction hω using Submodule.span_induction with
  | mem _ hx => obtain ⟨a, rfl⟩ := hx; exact D a
  | zero => exact zero
  | add x y _ _ hx hy => exact add x y hx hy
  | smul a x _ hx => exact smul a x hx

@[simp] lemma fst_phi (ω : Ω[A⁄R]) : fst (phi R A ω) = ExteriorAlgebra.ι A ω := by
  have h : (_root_.OAI.Algebra.DeRham.Basic.Sq.fstAlgHom R A).toLinearMap.comp (phi R A) = ExteriorAlgebra.ι A := by
    refine LinearMap.ext_on (KaehlerDifferential.span_range_derivation R A) ?_
    rintro _ ⟨a, rfl⟩
    simp
  exact congrArg (fun f => f ω) h

lemma snd_phi_smul (a : A) (ω : Ω[A⁄R]) :
    snd (phi R A (a • ω)) =
      a • snd (phi R A ω) +
        ExteriorAlgebra.ι A (KaehlerDifferential.D R A a) * ExteriorAlgebra.ι A ω := by
  rw [map_smul, _root_.OAI.Algebra.DeRham.Basic.Sq.snd_smul, fst_phi]

/-- 微分的外微分是偶次元素，因而与所有一次元素
都可交换。 -/
lemma involute_snd_phi (ω : Ω[A⁄R]) :
    involute (snd (phi R A ω)) = snd (phi R A ω) := by
  induction ω using D_induction with
  | D a => simp
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | smul a x hx =>
      rw [snd_phi_smul, map_add, map_smul, hx, map_mul, involute_ι, involute_ι, neg_mul_neg]

lemma phi_mul_self (ω : Ω[A⁄R]) : phi R A ω * phi R A ω = 0 := by
  apply TrivSqZeroExt.ext
  · simp
  · rw [_root_.OAI.Algebra.DeRham.Basic.Sq.snd_mul, fst_phi, involute_ι, neg_mul, TrivSqZeroExt.snd_zero,
      ι_mul_eq_involute_mul_ι, involute_snd_phi, neg_add_cancel]

/-- 给定交换 `R`-代数 `A`，记 Kähler 微分模的外代数为 `E = ⋀_A Ω_{A/R}`。
令 `A` 在 `Sq R A = E × E` 上的作用由 `a ↦ (a,da)` 给出。这个 `A`-代数
同态将 `da` 映为 `(da,0)`，在任意微分形式 `ω` 上的值为 `(ω,dω)`，其第二
分量定义了外微分。 -/
def deRhamHom : ExtAlg R A →ₐ[A] _root_.OAI.Algebra.DeRham.Basic.Sq R A :=
  ExteriorAlgebra.lift A ⟨phi R A, phi_mul_self R A⟩

@[simp] lemma deRhamHom_ι (ω : Ω[A⁄R]) :
    deRhamHom R A (ExteriorAlgebra.ι A ω) = phi R A ω :=
  ExteriorAlgebra.lift_ι_apply A _ _ ω

@[simp] lemma fst_deRhamHom (x : ExtAlg R A) : fst (deRhamHom R A x) = x := by
  have h : (_root_.OAI.Algebra.DeRham.Basic.Sq.fstAlgHom R A).comp (deRhamHom R A) = AlgHom.id A (ExtAlg R A) := by
    apply ExteriorAlgebra.hom_ext
    ext ω
    simp
  exact AlgHom.congr_fun h x

/-- 设 `R` 为交换环，`A` 为交换 `R`-代数，记 `E = ⋀_A Ω_{A/R}` 为
Kähler 微分模的外代数。外微分是 `R`-线性映射 `d : E →
E`，由 `d(a) = da`、`d(da) = 0` 以及 `d(ωη) = dω η + (-1)^p ω dη` 确定，其中 `ω` 的次数为
`p`。外微分使次数增加一。 -/
def extDeriv : ExtAlg R A →ₗ[R] ExtAlg R A :=
  (_root_.OAI.Algebra.DeRham.Basic.Sq.sndLinear R A).comp ((deRhamHom R A).toLinearMap.restrictScalars R)

@[simp] lemma extDeriv_ι (ω : Ω[A⁄R]) :
    extDeriv R A (ExteriorAlgebra.ι A ω) = snd (phi R A ω) := by
  simp [extDeriv]

@[simp] lemma extDeriv_algebraMap (a : A) :
    extDeriv R A (algebraMap A (ExtAlg R A) a) =
      ExteriorAlgebra.ι A (KaehlerDifferential.D R A a) := by
  show snd (deRhamHom R A (algebraMap A (ExtAlg R A) a)) = _
  rw [AlgHom.commutes]
  rfl

/-- 外微分是外代数上的奇导子。 -/
lemma extDeriv_mul (x y : ExtAlg R A) :
    extDeriv R A (x * y) =
      involute x * extDeriv R A y + extDeriv R A x * y := by
  show snd (deRhamHom R A (x * y)) = _
  simp only [map_mul, _root_.OAI.Algebra.DeRham.Basic.Sq.snd_mul, fst_deRhamHom]
  rfl

/-- 微分形式相乘时，其次数相加。 -/
lemma mul_mem_exteriorPower {m n : ℕ} {x y : ExtAlg R A}
    (hx : x ∈ ⋀[A]^m Ω[A⁄R]) (hy : y ∈ ⋀[A]^n Ω[A⁄R]) :
    x * y ∈ ⋀[A]^(m + n) Ω[A⁄R] := by
  rw [ExteriorAlgebra.exteriorPower, pow_add]
  exact Submodule.mul_mem_mul hx hy

lemma ι_mem_exteriorPower (ω : Ω[A⁄R]) :
    ExteriorAlgebra.ι A ω ∈ ⋀[A]^1 Ω[A⁄R] := by simp


lemma snd_phi_mem (ω : Ω[A⁄R]) : snd (phi R A ω) ∈ ⋀[A]^2 Ω[A⁄R] := by

  induction ω using D_induction with
  | D a => simp
  | zero => simp
  | add x y hx hy => rw [map_add, TrivSqZeroExt.snd_add]; exact Submodule.add_mem _ hx hy
  | smul a x hx =>
      rw [snd_phi_smul]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ hx)
        (mul_mem_exteriorPower R A (ι_mem_exteriorPower R A _) (ι_mem_exteriorPower R A _))

/-- 外微分使微分形式的次数增加一。 -/
lemma extDeriv_mem (p : ℕ) {x : ExtAlg R A} (hx : x ∈ ⋀[A]^p Ω[A⁄R]) :
    extDeriv R A x ∈ ⋀[A]^(p + 1) Ω[A⁄R] := by
  induction p generalizing x with
  | zero =>
      rw [ExteriorAlgebra.exteriorPower, pow_zero, Submodule.one_eq_range] at hx
      obtain ⟨a, rfl⟩ := hx
      simp
  | succ p ih =>
      rw [ExteriorAlgebra.exteriorPower, pow_succ'] at hx
      refine Submodule.mul_induction_on hx ?_ ?_
      · rintro m hm n hn
        obtain ⟨ω, rfl⟩ := hm
        rw [extDeriv_mul, involute_ι, extDeriv_ι]
        refine Submodule.add_mem _ ?_ ?_
        · rw [neg_mul]
          have := mul_mem_exteriorPower R A (ι_mem_exteriorPower R A ω) (ih hn)
          rw [show 1 + (p + 1) = p + 1 + 1 by omega] at this
          exact Submodule.neg_mem _ this
        · have := mul_mem_exteriorPower R A (snd_phi_mem R A ω) hn
          rwa [show 2 + p = p + 1 + 1 by omega] at this
      · intro x y hx hy
        rw [map_add]
        exact Submodule.add_mem _ hx hy

/-! ### 微分形式 -/

/-- 设 `R` 为交换环，`A` 为交换 `R`-代数。相对微分
`p`-形式构成模 `⋀^p_A Ω_{A/R}`，即 Kähler 微分模的第 `p` 个外幂。
该模的元素是形如 `a₀ da₁ ∧ ⋯ ∧ daₚ` 的表达式之和。 -/
abbrev Form (p : ℕ) : Type u := ↥(⋀[A]^p Ω[A⁄R])

/-- 设 `R` 为交换环，`A` 为交换 `R`-代数。这个 `R`-线性的外微分
将相对微分 `p`-形式映为 `(p+1)`-形式。它在生成元上的作用是将 `a₀ da₁
∧ ⋯ ∧ daₚ` 映为 `da₀ ∧ da₁ ∧ ⋯ ∧ daₚ`。 -/
def differential (p : ℕ) : Form R A p →ₗ[R] Form R A (p + 1) where
  toFun x := ⟨extDeriv R A x, extDeriv_mem R A p x.2⟩
  map_add' _ _ := Subtype.ext (map_add (extDeriv R A) _ _)
  map_smul' r _ := Subtype.ext (map_smul (extDeriv R A) r _)

@[simp] lemma coe_differential (p : ℕ) (x : Form R A p) :
    (differential R A p x : ExtAlg R A) = extDeriv R A x := rfl

lemma extDeriv_smul (a : A) (x : ExtAlg R A) :
    extDeriv R A (a • x) =
      a • extDeriv R A x +
        ExteriorAlgebra.ι A (KaehlerDifferential.D R A a) * x := by
  simp [Algebra.smul_def, extDeriv_mul, AlgHom.commutes, extDeriv_algebraMap]

/-- 设 `R` 为交换环，`A` 为交换 `R`-代数。给定元素族 `v₀, …, v_{p-1}`，
其中各元素属于 `A`，这里给出相对微分形式 `dv₀ ∧ ⋯ ∧ dv_{p-1}`。当 `p =
0` 时，空楔积为常值零次形式 `1`。 -/
def exact (p : ℕ) (v : Fin p → A) : Form R A p :=
  exteriorPower.ιMulti A p fun i => KaehlerDifferential.D R A (v i)

@[simp] lemma coe_exact (p : ℕ) (v : Fin p → A) :
    (_root_.OAI.Algebra.DeRham.Basic.exact R A p v : ExtAlg R A) =
      ExteriorAlgebra.ιMulti A p fun i => KaehlerDifferential.D R A (v i) := rfl

/-- 恰当形式的楔积是闭形式。 -/
lemma extDeriv_exact (p : ℕ) (v : Fin p → A) :
    extDeriv R A (_root_.OAI.Algebra.DeRham.Basic.exact R A p v : ExtAlg R A) = 0 := by
  induction p with
  | zero =>
      rw [coe_exact, ExteriorAlgebra.ιMulti_zero_apply,
        ← map_one (algebraMap A (ExtAlg R A)), extDeriv_algebraMap]
      simp
  | succ p ih =>
      rw [coe_exact, ExteriorAlgebra.ιMulti_succ_apply, extDeriv_mul, involute_ι,
        extDeriv_ι, phi_D, TrivSqZeroExt.snd_inl, zero_mul, add_zero]
      have : (Matrix.vecTail fun i => KaehlerDifferential.D R A (v i)) =
          fun i => KaehlerDifferential.D R A (Matrix.vecTail v i) := rfl
      rw [this, ← coe_exact R A p (Matrix.vecTail v), ih (Matrix.vecTail v), mul_zero]

/-- 设 `R` 为交换环，`A` 为交换 `R`-代数。给定 `a₀ ∈ A` 及元素族 `v₀,
…, v_{p-1}`，其中各元素属于 `A`，这里构造相对微分 `p`-形式 `a₀ dv₀ ∧ ⋯ ∧ dv_{p-1}`，
它是 `⋀^p_A Ω_{A/R}` 的元素。 -/
def mk (p : ℕ) (a₀ : A) (v : Fin p → A) : Form R A p := a₀ • _root_.OAI.Algebra.DeRham.Basic.exact R A p v

@[simp] lemma coe_mk (p : ℕ) (a₀ : A) (v : Fin p → A) :
    (_root_.OAI.Algebra.DeRham.Basic.mk R A p a₀ v : ExtAlg R A) =
      a₀ • ExteriorAlgebra.ιMulti A p fun i => KaehlerDifferential.D R A (v i) := rfl

@[simp] lemma differential_mk (p : ℕ) (a₀ : A) (v : Fin p → A) :
    differential R A p (_root_.OAI.Algebra.DeRham.Basic.mk R A p a₀ v) = _root_.OAI.Algebra.DeRham.Basic.mk R A (p + 1) 1 (Fin.cons a₀ v) := by
  refine Subtype.ext ?_
  rw [coe_differential, coe_mk, coe_mk, extDeriv_smul, ← coe_exact, extDeriv_exact,
    smul_zero, zero_add, one_smul, ExteriorAlgebra.ιMulti_succ_apply]
  rfl

/-- 设 `R` 为交换环，`A` 为交换 `R`-代数。这个 `R`-线性映射将 `a ∈
A` 映为 `⋀^0_A Ω_{A/R}` 中相应的零次相对微分形式。 -/
def ofFunction : A →ₗ[R] Form R A 0 where
  toFun a := _root_.OAI.Algebra.DeRham.Basic.mk R A 0 a Fin.elim0
  map_add' a b := by simp [_root_.OAI.Algebra.DeRham.Basic.mk, add_smul]
  map_smul' r a := by simp [_root_.OAI.Algebra.DeRham.Basic.mk, smul_assoc]

lemma ofFunction_apply (a : A) : ofFunction R A a = _root_.OAI.Algebra.DeRham.Basic.mk R A 0 a Fin.elim0 := rfl

/-- 设 `R` 为交换环，`A` 为交换 `R`-代数。这个 `R`-线性映射将 `r ∈
R` 映为零次形式，其值为该元素在代数结构映射下落在 `A` 中的像。 -/
def ofConstant : R →ₗ[R] Form R A 0 :=
  (ofFunction R A).comp (Algebra.linearMap R A)

lemma ofConstant_apply (r : R) :
    ofConstant R A r = ofFunction R A (algebraMap R A r) := rfl

@[simp] lemma differential_ofFunction_algebraMap (r : R) :
    differential R A 0 (ofFunction R A (algebraMap R A r)) = 0 := by
  refine Subtype.ext ?_
  rw [ofFunction_apply, coe_differential, coe_mk, extDeriv_smul, ← coe_exact,
    extDeriv_exact, smul_zero, zero_add]
  simp

@[simp] lemma differential_ofConstant (r : R) :
    differential R A 0 (ofConstant R A r) = 0 := by
  rw [ofConstant_apply, differential_ofFunction_algebraMap]

/-! ### 生成元 -/

/-- 恰当形式在 `p` 次微分形式模中构成一组 `A`-模生成元。 -/
lemma span_exact (p : ℕ) :
    Submodule.span A (Set.range fun v : Fin p → A => _root_.OAI.Algebra.DeRham.Basic.exact R A p v) = ⊤ := by
  rw [← top_le_iff, ← exteriorPower.ιMulti_span_of_span A p Ω[A⁄R]
    (KaehlerDifferential.span_range_derivation R A), Submodule.span_le]
  rintro _ ⟨w, hw, rfl⟩
  choose v hv using fun i => hw ⟨i, rfl⟩
  exact Submodule.subset_span ⟨v, congrArg _ (funext hv)⟩

/-- 形如 `a₀ * d a₁ ∧ ⋯ ∧ d aₚ` 的微分形式在基环上张成所有 `p` 次微分形式。 -/
lemma span_mk (p : ℕ) :
    Submodule.span R (Set.range fun av : A × (Fin p → A) => _root_.OAI.Algebra.DeRham.Basic.mk R A p av.1 av.2) = ⊤ := by
  have key : ∀ x : Form R A p,
      x ∈ Submodule.span A (Set.range fun v : Fin p → A => _root_.OAI.Algebra.DeRham.Basic.exact R A p v) → ∀ a : A,
      a • x ∈ Submodule.span R (Set.range fun av : A × (Fin p → A) => _root_.OAI.Algebra.DeRham.Basic.mk R A p av.1 av.2) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy => obtain ⟨v, rfl⟩ := hy; exact fun a => Submodule.subset_span ⟨(a, v), rfl⟩
    | zero => simp
    | add y z _ _ hy hz =>
        exact fun a => by rw [smul_add]; exact Submodule.add_mem _ (hy a) (hz a)
    | smul b y _ hy => exact fun a => by rw [smul_smul]; exact hy _
  exact top_unique fun x _ => by simpa using key x (by rw [span_exact]; trivial) 1

/-- 若两个 `R`-线性映射以 `p` 次微分形式模为定义域，且在生成元上一致，则这两个映射相等。 -/
lemma linearMap_ext {M : Type*} [AddCommGroup M] [Module R M] {p : ℕ}
    {F G : Form R A p →ₗ[R] M} (h : ∀ a₀ v, F (_root_.OAI.Algebra.DeRham.Basic.mk R A p a₀ v) = G (_root_.OAI.Algebra.DeRham.Basic.mk R A p a₀ v)) : F = G :=
  LinearMap.ext_on (span_mk R A p) (by rintro _ ⟨⟨a₀, v⟩, rfl⟩; exact h a₀ v)

@[simp] lemma mk_smul_coeff (p : ℕ) (r : R) (a₀ : A) (v : Fin p → A) :
    _root_.OAI.Algebra.DeRham.Basic.mk R A p (r • a₀) v = r • _root_.OAI.Algebra.DeRham.Basic.mk R A p a₀ v :=
  smul_assoc r a₀ _

@[simp] lemma mk_zero_coeff (p : ℕ) (v : Fin p → A) : _root_.OAI.Algebra.DeRham.Basic.mk R A p 0 v = 0 :=
  zero_smul A _

/-- 要证明关于任意 `p` 次微分形式的命题，只需对生成元
`a₀ * d v₀ ∧ ... ∧ d vₚ₋₁` 验证该命题，并证明它对零元成立且在加法与数乘下封闭。 -/
@[elab_as_elim]
lemma mk_induction {p : ℕ} {motive : Form R A p → Prop} (x : Form R A p)
    (mk : ∀ (a₀ : A) (v : Fin p → A), motive (_root_.OAI.Algebra.DeRham.Basic.mk R A p a₀ v))
    (zero : motive 0) (add : ∀ x y, motive x → motive y → motive (x + y))
    (smul : ∀ (r : R) x, motive x → motive (r • x)) : motive x := by
  have hx : x ∈ Submodule.span R
      (Set.range fun av : A × (Fin p → A) => _root_.OAI.Algebra.DeRham.Basic.mk R A p av.1 av.2) := by
    rw [span_mk]; trivial
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨⟨a₀, v⟩, rfl⟩ := hy; exact mk a₀ v
  | zero => exact zero
  | add y z _ _ hy hz => exact add y z hy hz
  | smul r y _ hy => exact smul r y hy

/-! ### 函子性 -/

section Tower

variable (B : Type u) [CommRing B] [Algebra R B] [Algebra A B] [IsScalarTower R A B]

/-- 设 `R → A → B` 为交换代数塔。这个 `A`-代数同态 `⋀_A Ω_{A/R} →
⋀_B Ω_{B/R}` 将 `a` 映为它在 `B` 中的像，并将 `da` 映为该像的微分。 -/
def extAlgMap : ExtAlg R A →ₐ[A] ExtAlg R B :=
  ExteriorAlgebra.lift A
    ⟨((ExteriorAlgebra.ι B).restrictScalars A).comp (KaehlerDifferential.map R R A B),
      fun _ => ExteriorAlgebra.ι_sq_zero _⟩

@[simp] lemma extAlgMap_ι (ω : Ω[A⁄R]) :
    extAlgMap R A B (ExteriorAlgebra.ι A ω) =
      ExteriorAlgebra.ι B (KaehlerDifferential.map R R A B ω) :=
  ExteriorAlgebra.lift_ι_apply A _ _ ω

@[simp] lemma extAlgMap_algebraMap (a : A) :
    extAlgMap R A B (algebraMap A (ExtAlg R A) a) =
      algebraMap B (ExtAlg R B) (algebraMap A B a) := by aesop

@[simp] lemma extAlgMap_algebraMap_base (r : R) :
    extAlgMap R A B (algebraMap R (ExtAlg R A) r) = algebraMap R (ExtAlg R B) r := by simp


lemma extAlgMap_ιMulti (p : ℕ) (w : Fin p → Ω[A⁄R]) :

    extAlgMap R A B (ExteriorAlgebra.ιMulti A p w) =
      ExteriorAlgebra.ιMulti B p fun i => KaehlerDifferential.map R R A B (w i) := by
  induction p with
  | zero => simp [ExteriorAlgebra.ιMulti_zero_apply]
  | succ p ih =>
      rw [ExteriorAlgebra.ιMulti_succ_apply, map_mul, extAlgMap_ι,
        ExteriorAlgebra.ιMulti_succ_apply, ih (Matrix.vecTail w)]
      rfl

lemma extAlgMap_mem (p : ℕ) {x : ExtAlg R A} (hx : x ∈ ⋀[A]^p Ω[A⁄R]) :
    extAlgMap R A B x ∈ ⋀[B]^p Ω[B⁄R] := by
  induction p generalizing x with
  | zero =>
      rw [ExteriorAlgebra.exteriorPower, pow_zero, Submodule.one_eq_range] at hx
      obtain ⟨a, rfl⟩ := hx
      rw [ExteriorAlgebra.exteriorPower, pow_zero, Submodule.one_eq_range]
      exact ⟨algebraMap A B a, (extAlgMap_algebraMap R A B a).symm⟩
  | succ p ih =>
      rw [ExteriorAlgebra.exteriorPower, pow_succ'] at hx
      refine Submodule.mul_induction_on hx ?_ ?_
      · rintro _ ⟨ω, rfl⟩ n hn
        rw [map_mul, extAlgMap_ι]
        have := mul_mem_exteriorPower R B
          (ι_mem_exteriorPower R B (KaehlerDifferential.map R R A B ω)) (ih hn)
        rwa [show 1 + p = p + 1 by omega] at this
      · intro x y hx hy
        rw [map_add]
        exact Submodule.add_mem _ hx hy

/-- 设 `R → A → B` 为交换代数塔。对任意自然数 `p`，此 `R`-线性映射
将相对 `p`-形式从 `A` 映到 `B`，其作用方式是把 `A → B` 应用于
`a₀ da₁ ∧ ⋯ ∧ daₚ` 中的每个系数和每个函数。 -/
def mapTower (p : ℕ) : Form R A p →ₗ[R] Form R B p where
  toFun x := ⟨extAlgMap R A B x, extAlgMap_mem R A B p x.2⟩
  map_add' x y := Subtype.ext (map_add (extAlgMap R A B) _ _)
  map_smul' r x := Subtype.ext (by
    show extAlgMap R A B (r • (x : ExtAlg R A)) = r • extAlgMap R A B (x : ExtAlg R A)
    rw [Algebra.smul_def, map_mul, extAlgMap_algebraMap_base, Algebra.smul_def])

@[simp] lemma coe_mapTower (p : ℕ) (x : Form R A p) :
    (mapTower R A B p x : ExtAlg R B) = extAlgMap R A B x := rfl

end Tower

section AlgHomMap

variable {A}
variable {B C : Type u} [CommRing B] [CommRing C] [Algebra R B] [Algebra R C]

/-- 设 `A` 和 `B` 为交换环 `R` 上的交换代数，且 `f : A → B` 是
`R`-代数同态。它在相对 `p`-形式上诱导的映射将 `a₀ da₁ ∧ ⋯ ∧ daₚ` 映为
`f(a₀) d(f(a₁)) ∧ ⋯ ∧ d(f(aₚ))`。 -/
def map (f : A →ₐ[R] B) (p : ℕ) : Form R A p →ₗ[R] Form R B p :=
  letI := f.toAlgebra
  haveI : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
  mapTower R A B p

@[simp] lemma map_mk (f : A →ₐ[R] B) (p : ℕ) (a₀ : A) (v : Fin p → A) :
    _root_.OAI.Algebra.DeRham.Basic.map R f p (_root_.OAI.Algebra.DeRham.Basic.mk R A p a₀ v) = _root_.OAI.Algebra.DeRham.Basic.mk R B p (f a₀) fun i => f (v i) := by
  let _ := f.toAlgebra
  refine Subtype.ext ?_
  show extAlgMap R A B (_root_.OAI.Algebra.DeRham.Basic.mk R A p a₀ v : ExtAlg R A) =
    ((_root_.OAI.Algebra.DeRham.Basic.mk R B p (f a₀) fun i => f (v i) : Form R B p) : ExtAlg R B)
  rw [coe_mk, coe_mk, map_smul, extAlgMap_ιMulti]
  have hfam : (fun i => KaehlerDifferential.map R R A B (KaehlerDifferential.D R A (v i))) =
      fun i => KaehlerDifferential.D R B (f (v i)) := by
    funext i
    exact KaehlerDifferential.map_D R R A B (v i)
  rw [hfam]
  exact (algebraMap_smul (R := A) B a₀ _).symm

@[simp] lemma map_id (p : ℕ) : _root_.OAI.Algebra.DeRham.Basic.map R (AlgHom.id R A) p = LinearMap.id :=
  linearMap_ext R A fun a₀ v => by simp

@[simp] lemma map_comp (f : A →ₐ[R] B) (g : B →ₐ[R] C) (p : ℕ) :
    _root_.OAI.Algebra.DeRham.Basic.map R (g.comp f) p = (_root_.OAI.Algebra.DeRham.Basic.map R g p).comp (_root_.OAI.Algebra.DeRham.Basic.map R f p) :=
  linearMap_ext R A fun a₀ v => by simp

@[simp] lemma map_ofFunction (f : A →ₐ[R] B) (a : A) :
    _root_.OAI.Algebra.DeRham.Basic.map R f 0 (ofFunction R A a) = ofFunction R B (f a) := by
  rw [ofFunction_apply, map_mk, ofFunction_apply]
  congr 1
  exact funext fun i : Fin 0 => i.elim0

@[simp] lemma map_ofConstant (f : A →ₐ[R] B) (r : R) :
    _root_.OAI.Algebra.DeRham.Basic.map R f 0 (ofConstant R A r) = ofConstant R B r := by
  rw [ofConstant_apply, map_ofFunction, f.commutes, ofConstant_apply]

end AlgHomMap

end
end

end

end OAI.Algebra.DeRham.Basic
