import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Abelian.Projective.Dimension
import Mathlib.RingTheory.Finiteness.Defs
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic
universe u
variable (A : Type u) [Ring A]

/-- 小有限维数（little finitistic dimension）是所有投射维数有限的
有限生成模的实际投射维数的上确界。
零模的投射维数采用 Mathlib 的 -∞ 约定。 -/
def littleFinitisticDimension : WithBot ℕ∞ :=
  ⨆ (M : ModuleCat.{u} A) (_ : Module.Finite A M) (_ : projectiveDimension M < ⊤),
    projectiveDimension M

theorem le_littleFinitisticDimension (M : ModuleCat.{u} A) [Module.Finite A M]
    (h : projectiveDimension M < ⊤) :
    projectiveDimension M ≤ littleFinitisticDimension A := by
  unfold littleFinitisticDimension
  exact le_iSup_of_le M (le_iSup_of_le inferInstance (le_iSup_of_le h le_rfl))

/-- 若实际的有限生成模所取得的有限投射维数无上界，
则小有限维数为无穷。 -/
theorem littleFinitisticDimension_eq_top_of_unbounded
    (h : ∀ n : ℕ, ∃ M : ModuleCat.{u} A, Module.Finite A M ∧
      projectiveDimension M < ⊤ ∧ (n : WithBot ℕ∞) ≤ projectiveDimension M) :
    littleFinitisticDimension A = ⊤ := by
  apply ENat.WithBot.eq_top_iff_forall_ge.mpr
  intro n
  obtain ⟨M, hM, hfinite, hn⟩ := h n
  let := hM
  exact hn.trans (le_littleFinitisticDimension A M hfinite)

/-- 手稿中给出的具体下界模式已足够，但仍须对构造的各个模
证明所有关于投射维数有限的前提。 -/
theorem littleFinitisticDimension_eq_top_of_two_mul_bounds
    (h : ∀ m : ℕ, 0 < m → ∃ M : ModuleCat.{u} A, Module.Finite A M ∧
      projectiveDimension M < ⊤ ∧ ((2*m-2 : ℕ) : WithBot ℕ∞) ≤ projectiveDimension M) :
    littleFinitisticDimension A = ⊤ := by
  apply littleFinitisticDimension_eq_top_of_unbounded
  intro n
  obtain ⟨M,hM,hfinite,hm⟩ := h (n+1) (by omega)
  refine ⟨M,hM,hfinite,le_trans ?_ hm⟩
  exact_mod_cast (show n ≤ 2*(n+1)-2 by omega)
end LittleFinitistic

end

end OAI
