/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace OAI.Analysis.Foundations.SplitDerivativeNormalChart

open _root_.ContinuousLinearMap
open _root_.HasStrictFDerivAt

/-!
# 由分裂导数构造法坐标

若映射的严格导数为分裂单射，则加上其左逆的核中的向量，便可
将该映射延拓成局部坐标映射。这是反函数定理的应用，
无须预设展平等价。法向分量为零的切片恰好给出
原参数化在坐标域上的限制。要将该切片与整个几何支撑
等同起来，还需要局部嵌入的结论。
-/

noncomputable section

open _root_.Topology

namespace ContinuousLinearMap
open _root_.ContinuousLinearMap

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]

/-- 设 `E,F` 是完备非平凡赋范域
 `𝕜` 上的有限维赋范向量空间。若连续线性映射 `A : E → F` 和 `P : F → E` 满足 `P ∘ A = id`，则此连续
线性等价 `E × ker(P) ≅ F` 将 `(v,n)` 映到 `A(v)+n`。其逆映射把 `y` 映到
 `(P(y),y-A(P(y)))`。 -/
def splitKernelEquiv (A : E →L[𝕜] F) (P : F →L[𝕜] E)
    (h : P.comp A = ContinuousLinearMap.id 𝕜 E) : (E × P.ker) ≃L[𝕜] F :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => A z.1 + z.2
      invFun := fun y => (P y, ⟨y - A (P y), by
        have hPA : P (A (P y)) = P y := DFunLike.congr_fun h (P y)
        change P (y - A (P y)) = 0
        rw [map_sub, hPA, sub_self]⟩)
      left_inv := by
        intro z
        have hPA : P (A z.1) = z.1 := DFunLike.congr_fun h z.1
        have hz : P (z.2 : F) = 0 := z.2.property
        ext <;> simp [hPA, hz]
      right_inv := by intro y; dsimp; abel
      map_add' := by intros; simp only [Prod.fst_add, Prod.snd_add, map_add,
        Submodule.coe_add]; abel
      map_smul' := by intros; simp }

@[simp] theorem splitKernelEquiv_apply (A : E →L[𝕜] F) (P : F →L[𝕜] E)
    (h : P.comp A = ContinuousLinearMap.id 𝕜 E) (z : E × P.ker) :
    (splitKernelEquiv A) P h z = A z.1 + z.2 := rfl

@[simp] theorem splitKernelEquiv_symm_fst (A : E →L[𝕜] F) (P : F →L[𝕜] E)
    (h : P.comp A = ContinuousLinearMap.id 𝕜 E) (y : F) :
    (((splitKernelEquiv A) P h).symm y).1 = P y := rfl

end ContinuousLinearMap

namespace HasStrictFDerivAt
open _root_.HasStrictFDerivAt

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]
  {f : E → F} {A : E →L[𝕜] F} {a : E}

local instance splitNormalKernelComplete (P : F →L[𝕜] E) : CompleteSpace P.ker :=
  FiniteDimensional.complete 𝕜 P.ker

omit [CompleteSpace E] in
/-- 加入法向量使分裂单射导数变得可逆。 -/
theorem add_kernel (hf : HasStrictFDerivAt f A a) (P : F →L[𝕜] E)
    (h : P.comp A = ContinuousLinearMap.id 𝕜 E) :
    HasStrictFDerivAt (fun z : E × P.ker => f z.1 + z.2)
      ((_root_.OAI.Analysis.Foundations.SplitDerivativeNormalChart.ContinuousLinearMap.splitKernelEquiv A) P h).toContinuousLinearMap (a, 0) := by
  have h1 := hf.comp (a, (0 : P.ker))
    (ContinuousLinearMap.fst 𝕜 E P.ker).hasStrictFDerivAt
  have h2 := P.ker.subtypeL.hasStrictFDerivAt.comp
    (a, (0 : P.ker)) (ContinuousLinearMap.snd 𝕜 E P.ker).hasStrictFDerivAt
  convert h1.add h2 using 1 <;> rfl

/-- 设 `E,F` 是完备非平凡赋范域
 `𝕜` 上的有限维赋范向量空间。假定 `f : E → F` 的严格导数为 `A`，求导点为 `a`，且该导数有连续线性左逆
 `P`。这个从 `E × ker(P)` 到 `F` 的局部同胚在 `(a,0)` 附近由 `(v,n) ↦
f(v)+n` 给出。其局部逆由反函数定理给出。 -/
def normalChart (hf : HasStrictFDerivAt f A a) (P : F →L[𝕜] E)
    (h : P.comp A = ContinuousLinearMap.id 𝕜 E) :
    OpenPartialHomeomorph (E × P.ker) F :=
  ((add_kernel hf) P h).toOpenPartialHomeomorph _

@[simp] theorem normalChart_apply (hf : HasStrictFDerivAt f A a) (P : F →L[𝕜] E)
    (h : P.comp A = ContinuousLinearMap.id 𝕜 E) (z : E × P.ker) :
    (normalChart hf) P h z = f z.1 + z.2 := rfl

/-- 所选点属于坐标域。 -/
theorem normalChart_mem_source (hf : HasStrictFDerivAt f A a) (P : F →L[𝕜] E)
    (h : P.comp A = ContinuousLinearMap.id 𝕜 E) :
    (a, 0) ∈ ((normalChart hf) P h).source :=
  ((add_kernel hf) P h).mem_toOpenPartialHomeomorph_source

/-- 所选像点属于环境空间的坐标邻域。 -/
theorem normalChart_mem_target (hf : HasStrictFDerivAt f A a) (P : F →L[𝕜] E)
    (h : P.comp A = ContinuousLinearMap.id 𝕜 E) :
    f a ∈ ((normalChart hf) P h).target := by
  simpa using ((normalChart hf) P h).map_source ((normalChart_mem_source hf) P h)

/-- 法坐标逆映射把坐标域内每个由参数化得到的点
恰好映到其切向参数与零法坐标组成的点。 -/
theorem normalChart_symm_apply (hf : HasStrictFDerivAt f A a) (P : F →L[𝕜] E)
    (h : P.comp A = ContinuousLinearMap.id 𝕜 E) (v : E)
    (hv : (v, 0) ∈ ((normalChart hf) P h).source) :
    ((normalChart hf) P h).symm (f v) = (v, 0) := by
  simpa using ((normalChart hf) P h).left_inv hv

/-- 在环境目标区域内，法坐标为零等价于属于
坐标域中法坐标为零的部分的像。 -/
theorem normalChart_normal_eq_zero_iff (hf : HasStrictFDerivAt f A a) (P : F →L[𝕜] E)
    (h : P.comp A = ContinuousLinearMap.id 𝕜 E) (y : F)
    (hy : y ∈ ((normalChart hf) P h).target) :
    (((normalChart hf) P h).symm y).2 = 0 ↔
      ∃ v : E, (v, 0) ∈ ((normalChart hf) P h).source ∧ f v = y := by
  let e := (normalChart hf) P h
  constructor
  · intro hn
    change (e.symm y).2 = 0 at hn
    refine ⟨(e.symm y).1, ?_, ?_⟩
    · simpa only [← hn] using e.map_target hy
    · have hright := e.right_inv hy
      change f (e.symm y).1 + (e.symm y).2 = y at hright
      rw [hn] at hright
      simpa only [Submodule.coe_zero, add_zero] using hright
  · rintro ⟨v, hv, rfl⟩
    rw [(normalChart_symm_apply hf) P h v hv]

end HasStrictFDerivAt

end

end OAI.Analysis.Foundations.SplitDerivativeNormalChart
