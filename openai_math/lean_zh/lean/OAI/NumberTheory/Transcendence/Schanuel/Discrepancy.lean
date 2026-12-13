module
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
public import Mathlib
import OAI.NumberTheory.Transcendence.Fields.Kaehler
import OAI.NumberTheory.Transcendence.Proofs.ExponentialAndLogarithmIndependence
import OAI.NumberTheory.Transcendence.Schanuel.Proof
import OAI.NumberTheory.Transcendence.Schanuel.Reduction

namespace OAI.NumberTheory.Transcendence.Schanuel

open Complex KaehlerDifferential Module

/-- 泛导子相对于指数函数链式法则的偏差。 -/
@[expose] public noncomputable def discrepancy (z : ℂ) : Ω[ℂ⁄ℚ] :=
  D ℚ ℂ z - (exp z)⁻¹ • D ℚ ℂ (exp z)

noncomputable section

/-- 将指数偏差视为有理数域上的线性映射。 -/
@[expose] public def discrepancyLinear : ℂ →ₗ[ℚ] Ω[ℂ⁄ℚ] :=
  AddMonoidHom.toRatLinearMap {
    toFun := discrepancy
    map_zero' := by simp [discrepancy]
    map_add' x y := by
      have hx := exp_ne_zero x
      have hy := exp_ne_zero y
      have ex : (exp x * exp y)⁻¹ * exp x = (exp y)⁻¹ := by field_simp
      have ey : (exp x * exp y)⁻¹ * exp y = (exp x)⁻¹ := by field_simp
      rw [discrepancy, discrepancy, discrepancy, map_add, exp_add, Derivation.leibniz,
        smul_add, smul_smul, smul_smul, ex, ey]
      abel
  }

@[simp] public theorem discrepancyLinear_apply (z : ℂ) :
    discrepancyLinear z = discrepancy z := rfl

private theorem span_discrepancy (ι : Type) (z : ι → ℂ) :
    Submodule.span ℂ (Set.range (discrepancy ∘ z)) =
      Submodule.span ℂ ((Submodule.span ℚ (Set.range z)).map discrepancyLinear : Set Ω[ℂ⁄ℚ]) := by
  rw [Submodule.map_span, Submodule.span_span_of_tower, ← Set.range_comp]
  rfl

private theorem linearIndependent_discrepancy {ι : Type} [Finite ι] (z : ι → ℂ)
    (hz : LinearIndependent ℚ z) : LinearIndependent ℂ (discrepancy ∘ z) := by
  apply Fields.li_iff_dual.mpr
  intro y
  have hr := Ax.disc_complex Exponential.LogAI.assembled NoCounterexample.holds z hz
  obtain ⟨δ, hδ⟩ := LinearMap.range_eq_top.mp hr y
  refine ⟨δ.liftKaehlerDifferential, fun i => ?_⟩
  rw [Function.comp_apply, discrepancy, map_sub, map_smul, smul_eq_mul, ← div_eq_inv_mul,
    Derivation.liftKaehlerDifferential_comp_D, Derivation.liftKaehlerDifferential_comp_D]
  exact congrFun hδ i

/-- 有限元组各分量的偏差张成一个复向量空间，
其维数等于该元组的有理秩。 -/
public theorem finrank_span_discrepancy (ι : Type) [Finite ι] (z : ι → ℂ) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range (discrepancy ∘ z))) =
      Module.finrank ℚ (Submodule.span ℚ (Set.range z)) := by
  obtain ⟨κ, a, ha, hs, hi⟩ := exists_linearIndependent' ℚ z
  have : Finite κ := Finite.of_injective a ha
  let := Fintype.ofFinite κ
  rw [span_discrepancy, ← hs, ← span_discrepancy,
    finrank_span_eq_card (linearIndependent_discrepancy _ hi), finrank_span_eq_card hi]

/-- 存在同一个复数域上的有理线性导子，使它关于指数链式法则的偏差
在所有复数处都等于给定的加性映射的值。 -/
public theorem exists_derivation_discrepancy_eq (f : ℂ →+ ℂ) :
    ∃ δ : Derivation ℚ ℂ ℂ, ∀ z : ℂ, δ z - δ (exp z) / exp z = f z := by
  let b := Module.Free.chooseBasis ℚ ℂ
  have li : LinearIndependent ℂ (discrepancy ∘ b) :=
    linearIndependent_iff_finset_linearIndependent.mpr fun s =>
      linearIndependent_discrepancy _
        (linearIndependent_iff_finset_linearIndependent.mp b.linearIndependent s)
  obtain ⟨g, hg⟩ := Fields.exists_linearMap li (f ∘ b)
  have hg' : (g.restrictScalars ℚ).comp discrepancyLinear = f.toRatLinearMap := b.ext hg
  refine ⟨linearMapEquivDerivation ℚ ℂ g, fun z => ?_⟩
  have hz : g (discrepancy z) = f z := DFunLike.congr_fun hg' z
  rw [← hz, discrepancy, map_sub, map_smul, smul_eq_mul, div_eq_inv_mul]
  rfl

/-- 指数偏差定理的两种表述。 -/
public theorem exponential_discrepancies :
    (∀ (ι : Type) [Finite ι] (z : ι → ℂ),
      Module.finrank ℂ (Submodule.span ℂ (Set.range (discrepancy ∘ z))) =
        Module.finrank ℚ (Submodule.span ℚ (Set.range z))) ∧
    (∀ f : ℂ →+ ℂ, ∃ δ : Derivation ℚ ℂ ℂ, ∀ z : ℂ,
      δ z - δ (exp z) / exp z = f z) :=
  ⟨finrank_span_discrepancy, exists_derivation_discrepancy_eq⟩

end

end OAI.NumberTheory.Transcendence.Schanuel
