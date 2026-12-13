import OAI.Algebra.Finitistic.Selected.SelectedOrdinaryOrbit
import OAI.Algebra.Finitistic.Selected.SelectedPDConclusion
import OAI.Algebra.Finitistic.Basic
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace LittleFinitistic.Main
open SelectedOrdinaryAlgebra SelectedOrdinaryModules

/-- 固定的代数和每个具体的见证模在 ℂ 上都是有限维的。 -/
theorem algebra_finite : FiniteDimensional ℂ A := inferInstance

theorem test_finite (m : ℕ) [NeZero m] : FiniteDimensional ℂ (testModule m) := inferInstance

/-- 对于文稿中构造的这个固定的有限维复代数，对每个正整数 m，
都具体给出了有限生成模 N_m，其投射维数有限，
且满足所述的界。 -/
theorem projective_dimension_bounds (m : ℕ) [NeZero m] :
    ((2*m-2 : ℕ) : WithBot ℕ∞) ≤ projectiveDimension (testModule m) ∧
      projectiveDimension (testModule m) < ⊤ := by
  have h := SelectedOrdinaryOrbit.extinction m
  exact ⟨SelectedPDConclusion.lower_bound_of_survival (FiniteSelectionFamily.test m) (2*m-2) h.2,
    SelectedPDConclusion.finite_pd_of_extinction (FiniteSelectionFamily.test m) (2*m) h.1⟩

/-- 具体构造出的代数的小有限维数为无穷大。 -/
theorem infinite_littleFinitisticDimension : littleFinitisticDimension A = ⊤ := by
  apply littleFinitisticDimension_eq_top_of_two_mul_bounds
  intro m hm
  let : NeZero m := ⟨by omega⟩
  exact ⟨testModule m, inferInstance, (projective_dimension_bounds m).2,
    (projective_dimension_bounds m).1⟩

/-- 主定理明确指出固定的代数 A 是有限维的，
并对每个正整数 m 给出具体的有限生成见证模。 -/
theorem counterexample : FiniteDimensional ℂ A ∧ littleFinitisticDimension A = ⊤ ∧
    ∀ m : ℕ, 0 < m → ∃ N : ModuleCat.{0} A, Module.Finite A N ∧
      ((2*m-2 : ℕ) : WithBot ℕ∞) ≤ projectiveDimension N ∧ projectiveDimension N < ⊤ := by
  refine ⟨inferInstance, infinite_littleFinitisticDimension, ?_⟩
  intro m hm
  let : NeZero m := ⟨by omega⟩
  exact ⟨testModule m, inferInstance, projective_dimension_bounds m⟩

theorem exists_counterexample :
    ∃ (A : Type) (_ : Ring A) (_ : Algebra ℂ A),
      FiniteDimensional ℂ A ∧ littleFinitisticDimension A = ⊤ ∧
        ∀ m : ℕ, 0 < m → ∃ N : ModuleCat.{0} A, Module.Finite A N ∧
          ((2*m-2 : ℕ) : WithBot ℕ∞) ≤ projectiveDimension N ∧
            projectiveDimension N < ⊤ := by
  exact ⟨SelectedOrdinaryAlgebra.A, inferInstance, inferInstance, counterexample⟩

end LittleFinitistic.Main

end

end OAI
