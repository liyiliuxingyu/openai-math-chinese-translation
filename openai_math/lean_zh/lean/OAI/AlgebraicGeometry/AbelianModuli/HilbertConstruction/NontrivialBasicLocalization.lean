import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Ideal.Maximal
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 非零的基本开集局部化 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.NontrivialBasicLocalization

noncomputable section

/-! 非零环的基本开覆盖中至少有一处局部化为非零环。 -/

universe u

theorem exists_nontrivial_away_of_span_top (R : Type u) [CommRing R] [Nontrivial R]
    (s : Set R) (hs : Ideal.span s = ⊤) : ∃ r ∈ s, Nontrivial (Localization.Away r) := by
  classical
  obtain ⟨p, hp⟩ := Ideal.exists_maximal R
  have he : ∃ r ∈ s, r ∉ p := by
    by_contra! h
    have ht : (⊤ : Ideal R) ≤ p := by
      rw [← hs]
      exact Ideal.span_le.mpr h
    exact hp.ne_top (top_le_iff.mp ht)
  obtain ⟨r, hr, hrp⟩ := he
  refine ⟨r, hr, (IsLocalization.toLocalizationMap (Submonoid.powers r) (Localization.Away r)).nontrivial ?_⟩
  rintro ⟨n, hn⟩
  have hpow : r ^ n ∈ p := Eq.mpr (congrArg (fun a : R => a ∈ p) hn) p.zero_mem
  exact hrp (hp.isPrime.mem_of_pow_mem n hpow)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.NontrivialBasicLocalization
