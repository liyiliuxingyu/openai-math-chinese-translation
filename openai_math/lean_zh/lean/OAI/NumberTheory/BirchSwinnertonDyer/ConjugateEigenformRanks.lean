module
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
public import Mathlib
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Flute.Main

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Flute

open CongruenceSubgroup UpperHalfPlane
open scoped MatrixGroups ModularForm

/--
Γ₁(N) 上的归一化权二尖点特征形式，其傅里叶系数为
`a`，狄利克雷特征为 `χ`。菱形算子作用律使用右下角矩阵元。
通过在*所有*素数处的通常系数公式给出 Hecke 特征形式条件
（χ 在非单位元上取零）。各定理中使用此条件时假设 N 非零，
这里不要求该形式是新形式。
-/
def IsNormalizedEigenform (a : ℕ → ℂ) {N : ℕ} (χ : DirichletCharacter ℂ N) : Prop :=
  ∃ f : CuspForm (Gamma1 N) 2,
    (∀ z : ℍ, HasSum (fun n => a n * Function.Periodic.qParam 1 z ^ n) (f z)) ∧
    (∀ γ ∈ Gamma0 N,
      (f : ℍ → ℂ) ∣[(2 : ℤ)] γ = χ (γ 1 1) • (f : ℍ → ℂ)) ∧
    a 1 = 1 ∧
    ∀ p : ℕ, p.Prime → ∀ n : ℕ, a p * a n = a (p * n) +
      if p ∣ n then p * χ p * a (n / p) else 0

/-- 一个归一化权二尖点特征形式的所有 Galois 共轭
的 L 函数都是整函数，且在 1 处具有相同的消没阶。 -/
theorem conjugate_eigenform_ranks {N : ℕ} [NeZero N] (a : ℕ → ℂ)
    (χ : DirichletCharacter ℂ N) (ha : IsNormalizedEigenform a χ) :
    ∃ r : ℕ, ∀ σ : ℂ ≃+* ℂ, ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
      (∀ s : ℂ, 3 / 2 < s.re → HasSum (fun n : ℕ => σ (a n) / (n : ℂ) ^ s) (L s)) ∧
      analyticOrderAt L 1 = r := by
  have book := theorem_flute.forms a χ ha
  let := book.finite
  obtain ⟨A, ρ, e, hA⟩ := book.associated
  have rank := (theorem_flute.general A ρ hA.av).trivial e hA.gallery
  refine ⟨multiplicity A (e (E a).val) (unit ℚ).ρ, ?_⟩
  intro σ
  let τ : Emb a := σ.toRingHom.toRatAlgHom.comp (E a).val
  have heq : multiplicity A (e (E a).val) (unit ℚ).ρ = multiplicity A (e τ) (unit ℚ).ρ :=
    Nat.eq_of_mul_eq_mul_right (Module.finrank_pos (R := ℚ) (M := E a))
      ((rank _).trans (rank τ).symm)
  rw [heq]
  exact (book.result A ρ e hA τ).2

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Flute
