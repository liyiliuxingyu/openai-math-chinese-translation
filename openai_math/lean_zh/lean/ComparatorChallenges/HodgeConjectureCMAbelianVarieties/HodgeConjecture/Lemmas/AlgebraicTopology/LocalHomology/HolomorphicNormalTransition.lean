/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import HodgeConjecture.Lemmas.AlgebraicTopology.LocalHomology.ChartFundamentalClassInvariance
import HodgeConjecture.Lemmas.AlgebraicTopology.LocalHomology.ChartFundamentalClassGenerator
import Mathlib.Analysis.Calculus.FDeriv.Prod

namespace OAI.AlgebraicTopology.LocalHomology.HolomorphicNormalTransition

/-!
# 保持支撑集的全纯过渡映射的法向导数

保持法向坐标为零的平面这一条件迫使导数中从切向到法向的分块
为零。再对局部互逆恒等式求导，即可构造出互逆的法向分块。
法向映射的可逆性和保定向性都可由给定的
保持支撑集的全纯坐标过渡映射推出。
-/

noncomputable section

open _root_.Topology Filter _root_.CategoryTheory

section
namespace Singular

section GeneralNormal

variable {E N : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup N] [NormedSpace ℂ N]

/-- 设 `E,N` 为复赋范向量空间，`A : E × N → E × N` 为连续复线性
映射。它的法向分块是由 `v ↦ (A(0,v)).2` 给出的连续线性映射 `N → N`，即
`A` 限制到第二个直和项后所取的第二个分量。 -/
def normalBlock (A : (E × N) →L[ℂ] (E × N)) : N →L[ℂ] N :=
  (ContinuousLinearMap.snd ℂ E N).comp (A.comp (ContinuousLinearMap.inr ℂ E N))

@[simp] theorem normalBlock_apply (A : (E × N) →L[ℂ] (E × N)) (v : N) :
    normalBlock A v = (A (0, v)).2 := rfl

/-- 对保持法向坐标为零的平面这一条件求导，得到混合导数分块为零。 -/
theorem normal_tangent_derivative_eq_zero {f : (E × N) → (E × N)}
    {A : (E × N) →L[ℂ] (E × N)} {a : E}
    (hf : HasFDerivAt f A (a, 0))
    (hplane : ∀ᶠ v in 𝓝 a, (f (v, 0)).2 = 0) (v : E) : (A (v, 0)).2 = 0 := by
  have hc := (ContinuousLinearMap.snd ℂ E N).hasFDerivAt.comp a
    (hf.comp a (ContinuousLinearMap.inl ℂ E N).hasFDerivAt)
  have hp : (fun v : E => (f (v, 0)).2) =ᶠ[𝓝 a] fun _ => (0 : N) := hplane
  have heq := (hc.congr_of_eventuallyEq hp.symm).unique (hasFDerivAt_const (0 : N) a)
  exact DFunLike.congr_fun heq v

/-- 若逆映射的导数保持切平面，且环境空间上的导数有左逆，
则相应的法向分块也有左逆。 -/
theorem normalBlock_leftInverse (A B : (E × N) →L[ℂ] (E × N))
    (hBA : B.comp A = ContinuousLinearMap.id ℂ (E × N))
    (hBT : ∀ v : E, (B (v, 0)).2 = 0) :
    Function.LeftInverse (normalBlock B) (normalBlock A) := by
  intro v
  have h := congrArg Prod.snd (DFunLike.congr_fun hBA (0, v))
  have hs : A (0, v) = ((A (0, v)).1, 0) + (0, (A (0, v)).2) := by simp
  change (B (A (0, v))).2 = v at h
  rw [hs, map_add, Prod.snd_add, hBT, zero_add] at h
  exact h

variable (e : OpenPartialHomeomorph (E × N) (E × N)) (a : E)
  (ha : (a, 0) ∈ e.source)
  (hplane : ∀ p ∈ e.source, (e p).2 = 0 ↔ p.2 = 0)
  (he : AnalyticAt ℂ e (a, 0)) (hei : AnalyticAt ℂ e.symm (e (a, 0)))

omit [NormedSpace ℂ E] [NormedSpace ℂ N] in
include ha hplane in
theorem normalTransition_center_normal : (e (a, 0)).2 = 0 :=
  (hplane (a, 0) ha).mpr rfl

include ha hplane he in
theorem normalTransition_tangent_derivative (v : E) :
    (fderiv ℂ e (a, 0) (v, 0)).2 = 0 := by
  apply normal_tangent_derivative_eq_zero he.differentiableAt.hasFDerivAt
  filter_upwards [(continuousAt_id.prodMk continuousAt_const)
    (e.open_source.mem_nhds ha)] with w hw
  exact (hplane (w, 0) hw).mpr rfl

include ha hplane hei in
theorem normalTransition_inverse_tangent_derivative (v : E) :
    (fderiv ℂ e.symm (e (a, 0)) (v, 0)).2 = 0 := by
  have hcenter : e (a, 0) = ((e (a, 0)).1, (0 : N)) :=
    Prod.ext rfl (normalTransition_center_normal e a ha hplane)
  have hder := hei.differentiableAt.hasFDerivAt
  rw [hcenter] at hder
  have htarget : ((e (a, 0)).1, (0 : N)) ∈ e.target := hcenter ▸ e.map_source ha
  have hzero : ∀ᶠ w in 𝓝 (e (a, 0)).1, (e.symm (w, 0)).2 = 0 := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const)
      (e.open_target.mem_nhds htarget)] with w hw
    change (w, 0) ∈ e.target at hw
    apply (hplane (e.symm (w, 0)) (e.map_target hw)).mp
    rw [e.right_inv hw]
  simpa only [← hcenter] using normal_tangent_derivative_eq_zero hder hzero v

include ha he hei in
theorem normalTransition_derivative_leftInverse :
    (fderiv ℂ e.symm (e (a, 0))).comp (fderiv ℂ e (a, 0)) =
      ContinuousLinearMap.id ℂ (E × N) := by
  have h := hei.differentiableAt.hasFDerivAt.comp (a, (0 : N)) he.differentiableAt.hasFDerivAt
  have hi : (e.symm ∘ e) =ᶠ[𝓝 (a, (0 : N))] id := e.eventually_left_inverse ha
  exact (h.congr_of_eventuallyEq hi.symm).unique (hasFDerivAt_id _)

include ha he hei in
theorem normalTransition_derivative_rightInverse :
    (fderiv ℂ e (a, 0)).comp (fderiv ℂ e.symm (e (a, 0))) =
      ContinuousLinearMap.id ℂ (E × N) := by
  have hder : HasFDerivAt e (fderiv ℂ e (a, 0)) (e.symm (e (a, 0))) := by
    rw [e.left_inv ha]
    exact he.differentiableAt.hasFDerivAt
  have h := hder.comp (e (a, 0)) hei.differentiableAt.hasFDerivAt
  have hi : (e ∘ e.symm) =ᶠ[𝓝 (e (a, (0 : N)))] id := e.eventually_right_inverse' ha
  exact (h.congr_of_eventuallyEq hi.symm).unique (hasFDerivAt_id _)

/-- 设 `e` 为 `E × N` 上的局部同胚，其中 `E,N` 是复赋范向量空间，
且该同胚保持 `N = 0` 所定义的点集。设 `e` 及其逆分别在 `(a,0)` 和 `e(a,0)` 处解析。
这里给出的 `N` 上的连续复线性同构为 `v ↦ (De_(a,0)(0,v)).2`，其逆为
`e⁻¹` 在 `e(a,0)` 处的导数中的相应分块。 -/
def normalTransitionDerivativeEquiv : N ≃L[ℂ] N where
  toLinearEquiv :=
    { toLinearMap := normalBlock (fderiv ℂ e (a, 0))
      invFun := normalBlock (fderiv ℂ e.symm (e (a, 0)))
      left_inv := normalBlock_leftInverse _ _
        (normalTransition_derivative_leftInverse e a ha he hei)
        (normalTransition_inverse_tangent_derivative e a ha hplane hei)
      right_inv := normalBlock_leftInverse _ _
        (normalTransition_derivative_rightInverse e a ha he hei)
        (normalTransition_tangent_derivative e a ha hplane he) }
  continuous_toFun := (normalBlock (fderiv ℂ e (a, 0))).continuous
  continuous_invFun := (normalBlock (fderiv ℂ e.symm (e (a, 0)))).continuous

@[simp] theorem normalTransitionDerivativeEquiv_apply (v : N) :
    normalTransitionDerivativeEquiv e a ha hplane he hei v =
      (fderiv ℂ e (a, 0) (0, v)).2 := rfl

/-- 映射限制到横截的法向纤维后，其导数就是法向导数。 -/
theorem normalTransition_hasFDerivAt :
    HasFDerivAt (fun v : N => (e (a, v)).2)
      (normalTransitionDerivativeEquiv e a ha hplane he hei).toContinuousLinearMap 0 := by
  have h := (ContinuousLinearMap.snd ℂ E N).hasFDerivAt.comp (0 : N)
    (he.differentiableAt.hasFDerivAt.comp (0 : N) (hasFDerivAt_prodMk_right a 0))
  convert h using 1 <;> rfl

end GeneralNormal

section StandardNormal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

variable (c : ℕ)
  (e : OpenPartialHomeomorph (E × (Fin c → ℂ)) (E × (Fin c → ℂ))) (a : E)
  (ha : (a, 0) ∈ e.source)
  (hplane : ∀ p ∈ e.source, (e p).2 = 0 ↔ p.2 = 0)
  (he : AnalyticAt ℂ e (a, 0)) (hei : AnalyticAt ℂ e.symm (e (a, 0)))

/-- 设 `E` 为复赋范向量空间，`e` 为 `E × ℂ^c` 上的局部坐标变换。固定 `a
∈ E`。函数 `ℂ^c → ℂ^c` 将 `v` 映为法向分量 `(e(a,v)).2`。其几何
定义域由满足 `(a,v)` 属于 `e` 定义域的所有 `v` 组成。 -/
def normalTransitionMap (v : Fin c → ℂ) : Fin c → ℂ := (e (a, v)).2

/-- 只使用对应的完整坐标点位于过渡映射定义域中的法向参数。 -/
def normalTransitionDomain : Set (Fin c → ℂ) := {v | (a, v) ∈ e.source}

omit [NormedSpace ℂ E] in
theorem normalTransitionDomain_isOpen : IsOpen (normalTransitionDomain c e a) :=
  e.open_source.preimage (continuous_const.prodMk continuous_id)

omit [NormedSpace ℂ E] in
include ha hplane in
@[simp] theorem normalTransitionMap_zero : normalTransitionMap c e a 0 = 0 :=
  normalTransition_center_normal e a ha hplane

omit [NormedSpace ℂ E] in
theorem normalTransitionMap_continuousOn :
    ContinuousOn (normalTransitionMap c e a) (normalTransitionDomain c e a) :=
  (e.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ hv => hv)).snd

include ha hplane he hei in
/-- 法向映射在充分小的法向邻域内保持精确归一化的
复局部类。 -/
theorem exists_open_normalTransition_localClass_invariance :
    ∃ (W : Set (Fin c → ℂ)) (hW : W ⊆ normalTransitionDomain c e a)
      (hne : ∀ v, v ∈ W → v ≠ 0 → normalTransitionMap c e a v ≠ 0),
      IsOpen W ∧ 0 ∈ W ∧
      ∀ z : _root_.OAI.AlgebraicTopology.Singular.Cohomology.RelativeHomology ℚ (_root_.OAI.AlgebraicTopology.Singular.RelativePairExcision.neighborhoodPointComplementPair W 0) (2 * c),
        _root_.OAI.AlgebraicTopology.Singular.CohomologyTo.relativeHomologyMap ℚ (2 * c) (_root_.OAI.AlgebraicTopology.Singular.RelativePairExcision.neighborhoodPointComplementPairMap W 0) z =
          _root_.OAI.AlgebraicTopology.LocalHomology.ComplexClass.Singular.standardComplexLocalClass ℚ c →
        _root_.OAI.AlgebraicTopology.Singular.CohomologyTo.relativeHomologyMap ℚ (2 * c)
          (_root_.OAI.AlgebraicTopology.LocalHomology.ComplexClassDifferentiableInvariance.Singular.complexNeighborhoodPuncturedPairMapOf c W (normalTransitionMap c e a)
            ((normalTransitionMap_continuousOn c e a).mono hW)
            hne) z = _root_.OAI.AlgebraicTopology.LocalHomology.ComplexClass.Singular.standardComplexLocalClass ℚ c := by
  let L := normalTransitionDerivativeEquiv e a ha hplane he hei
  let A := _root_.OAI.AlgebraicTopology.LocalHomology.ChartFundamentalClassInvariance.Singular.complexMatrixOfContinuousLinearMap c L.toContinuousLinearMap
  have hA : A.det ≠ 0 :=
    _root_.OAI.AlgebraicTopology.LocalHomology.ChartFundamentalClassInvariance.Singular.complexMatrixOfContinuousLinearMap_det_ne_zero c L.toContinuousLinearMap L.injective
  have hAL : (A.mulVecLin.toContinuousLinearMap : (Fin c → ℂ) →L[ℂ] (Fin c → ℂ)) =
      L.toContinuousLinearMap :=
    ContinuousLinearMap.ext fun v =>
      _root_.OAI.AlgebraicTopology.LocalHomology.ChartFundamentalClassInvariance.Singular.complexMatrixOfContinuousLinearMap_mulVec c L.toContinuousLinearMap v
  apply _root_.OAI.AlgebraicTopology.LocalHomology.ComplexClassDifferentiableInvariance.Singular.exists_open_complexDifferentiable_localClass_invariance c A hA
    (normalTransitionDomain c e a) (normalTransitionDomain_isOpen c e a) ha
    (normalTransitionMap c e a) (normalTransitionMap_continuousOn c e a)
    (normalTransitionMap_zero c e a ha hplane)
  rw [hAL]
  exact normalTransition_hasFDerivAt e a ha hplane he hei

end StandardNormal

end Singular
end

end

end OAI.AlgebraicTopology.LocalHomology.HolomorphicNormalTransition
