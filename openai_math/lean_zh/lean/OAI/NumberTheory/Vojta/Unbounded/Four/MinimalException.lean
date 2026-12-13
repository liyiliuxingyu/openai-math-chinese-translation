module
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
public import OAI.NumberTheory.Vojta.Unbounded.Four.ExceptionOfHeightBounds
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.Bounds

namespace OAI.NumberTheory.Vojta.Unbounded

open Four

/-- 四项情形下的最小例外集及其方程的可计算性。 -/
public theorem minimal_four_term_exception :
  (∀ c : ℝ, 1 < c → Smallest c) ∧ CanCompute toQbar bad :=
  (minimalException_of_forms LinearForms.uniformFormsBound).1

namespace Four

/-- 例外曲线的次数上界。 -/
public theorem curve_degree_bound :
    DegreeBound (fun n => LinearForms.JetCount.exceptionalDegree 3 4 (HigherAbc.prec 3 n)) :=
  (minimalException_of_forms LinearForms.uniformFormsBound).2

end Four

end OAI.NumberTheory.Vojta.Unbounded
