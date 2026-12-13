import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Definitions
import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Components
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 分支的商空间表示 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.ComponentQuotients

noncomputable section

/-! ReferenceFamily 的命题陈述，其证明由已完成的形式化给出。 -/

open OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Components

variable {E : Type}
  [Field E] [NumberField E] [Algebra ℚ E]
  [NumberField.IsCMField E] [IsGalois ℚ E]

/--
ReferenceFamily 表明，当全级别为某个固定整数的倍数时，可得到紧射影
PEL 模空间的分支，其中包括指定的 SU 主同余子群所给出的商空间。

模性质涉及 K 上的所有测试概形以及指定级别的所有 PEL 族。
最终的模问题中不再保留
辅助标记。
-/
theorem moduli_components_and_principal_congruence_quotients
    (s : ℕ)
    (hs : 0 < s)
    (hdegree : Module.finrank ℚ E = 2 * s)
    (P : Datum.RankThreePELDatum E s)
    (hP : P.IsAdmissible)
    {K : Type} [Field K] [NumberField K]
    (iota : E →+* K)
    (κ : K →+* ℂ)
    (h_embedding : κ.comp iota = P.μ)
    -- 固定所指定的有限阿代尔数据的开子群。
    (Kaux : OpenSubgroup P.FiniteSpecialUnitary)
    (M : ℕ)
    (hM : 0 < M) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ M ∣ N₀ ∧
      ∀ N : ℕ, 0 < N → N₀ ∣ N →
        -- 级别足够深时，酉群的级别子群上的行列式恒为一。
        (∀ g : NumberTheory.ArithmeticGroups.Data.CongruenceLevel.VE E ≃ₗ[E] NumberTheory.ArithmeticGroups.Data.CongruenceLevel.VE E,
          NumberTheory.ArithmeticGroups.Data.CongruenceLevel.PrincipalLevel P.b P.lattice N g →
            LinearMap.det g.toLinearMap = 1) ∧
        -- 阿代尔级别子群固定给定的有限数据。
        P.adelicPrincipalLevel N ≤ Kaux.toSubgroup ∧
        ∃ Γ : Subgroup (NumberTheory.ArithmeticGroups.Data.CongruenceLevel.VE E ≃ₗ[E] NumberTheory.ArithmeticGroups.Data.CongruenceLevel.VE E),
          (∀ g,
            g ∈ Γ ↔
              Definitions.SpecialUnitaryPrincipalLevel P.b P.lattice N g) ∧
          (∀ g ∈ Γ, ∀ k : ℕ,
            0 < k → g ^ k = 1 → g = 1) ∧
          ∃ S : Models.FinePELModel P iota N,
            S.IsFine ∧
            S.HasProjectiveBallComponents κ ∧
            ∃ (C₀ : S.ComplexComponent κ) (X : Foundations.Scheme.IntegralProjective.IntegralProjectiveVariety),
              S.IsProjectiveComponent κ C₀ X ∧ P.IsUniformizedBy X Γ := by
  exact Components.moduli_components_unconditional s hs hdegree P hP iota κ h_embedding Kaux M hM

end

end OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.ComponentQuotients
