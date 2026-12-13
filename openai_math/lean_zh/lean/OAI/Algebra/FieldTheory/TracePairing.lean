import Mathlib.RingTheory.Trace.Basic
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 迹配对 -/

namespace OAI.Algebra.FieldTheory.TracePairing.HodgeTracePairing

universe u v

/-- TracePairing 断言有限可分域扩张的迹配对非退化。 -/
theorem trace_pairing_nondegenerate
    (K : Type u) (L : Type v)
    [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] :
    (Algebra.traceForm K L).Nondegenerate := by
  exact traceForm_nondegenerate K L

end OAI.Algebra.FieldTheory.TracePairing.HodgeTracePairing
