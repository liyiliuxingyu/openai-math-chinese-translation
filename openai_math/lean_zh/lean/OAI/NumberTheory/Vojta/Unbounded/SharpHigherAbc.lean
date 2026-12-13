module
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
public import OAI.NumberTheory.Vojta.Unbounded.HigherAbc.HeightInequality
import OAI.NumberTheory.Vojta.Unbounded.HigherAbc.JacobianBound
import OAI.NumberTheory.Vojta.Unbounded.RelativeJacobian

namespace OAI.NumberTheory.Vojta.Unbounded

/-- 定理 B。对变动的数域，精确的高维 abc 不等式在一个齐次方程的零点集之外成立。
对三元组，定义该零点集的多项式为 1。 -/
public theorem sharp_higher_abc :
  ∀ (n : ℕ), 2 ≤ n → ∀ (ε : ℝ), 0 < ε → ∀ (b : ℕ), 1 ≤ b →
    ∃ P : MvPolynomial (Fin n) ℚ,
      P ≠ 0 ∧
      P.IsHomogeneous P.totalDegree ∧
      (n = 2 → P = 1) ∧
      ∀ u : ℝ, 0 < u →
        ∃ C : ℝ, ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
          (a : Fin (n+1) → E),
          ∑ i, a i = 0 →
          (∀ i, a i ≠ 0) →
          MvPolynomial.aeval (a ∘ Fin.castSucc) P ≠ 0 →
          Module.finrank F (ratioField F a) ≤ b →
            tupleHeight a ≤ (1 + ε) * (radical a + charge F E) + C * cost u F :=
  HigherAbc.of_relativeJacobian relativeJacobianBound

end OAI.NumberTheory.Vojta.Unbounded
