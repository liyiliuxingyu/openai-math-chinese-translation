module
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
public import OAI.NumberTheory.ExtendedRiemannHypothesis.DedekindZeta
public import Mathlib.NumberTheory.LSeries.Nonvanishing

/-! # 戴德金 ζ 函数临界线定理在有理数域上的特例 -/

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open NumberField

/-- 对任意数域，消去极点后的戴德金 ζ 函数是整函数，
在 1 处取值非零，并满足扩展黎曼猜想。
在右半平面上成立的等式唯一确定这个整函数。 -/
def CriticalLine : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 1 ≠ 0 ∧
      (∀ s : ℂ, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta K s) ∧
      (∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → s.re = 1 / 2)


/-- 每个范数恰好对应一个理想（包括范数为零的零理想）。 -/
theorem cardinality_ideals_rat (n : ℕ) :
    Nat.card {I : Ideal (𝓞 ℚ) // I.absNorm = n} = 1 := by
  let A : Ideal (𝓞 ℚ) := Ideal.span {↑n}
  have hA : A.absNorm = n := by
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, Module.finrank_self, pow_one]
  refine Nat.card_eq_one_iff_exists.mpr ⟨⟨A, hA⟩, ?_⟩
  rintro ⟨I, hI⟩
  suffices A = I from Subtype.ext this.symm
  rcases eq_or_ne n 0 with rfl | hn
  · rw [Ideal.absNorm_eq_zero_iff.mp hA, Ideal.absNorm_eq_zero_iff.mp hI]
  have h : A ≤ I := by simpa only [hI] using I.span_singleton_absNorm_le
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr h
  rw [hJ, map_mul, hI] at hA
  have : J = ⊤ :=
    Ideal.absNorm_eq_one_iff.mp (mul_left_cancel₀ hn (hA.trans (mul_one n).symm))
  rw [hJ, this, ← Ideal.one_eq_top, mul_one]

variable {s : ℂ}

theorem dedekindZeta_rat (hs : 1 < s.re) :
    dedekindZeta ℚ s = riemannZeta s := by
  rw [dedekindZeta, ← LSeries_one_eq_riemannZeta hs]
  simp only [cardinality_ideals_rat, Nat.cast_one]
  rfl

/-- 在 ℚ 上，亚纯延拓就是黎曼 ζ 函数
（不计极点处取值的约定）。 -/
theorem IsContinuation.meromorphicZeta_eq_riemannZeta {g : ℂ → ℂ}
    (hg : IsContinuation ℚ g) (hs : s ≠ 1) :
    meromorphicZeta g s = riemannZeta s := by
  have heq : g = riemannZeta₁ := by
    refine hg.eq_of_agrees differentiable_riemannZeta₁ (fun z hz ↦ ?_)
    have hz' : z ≠ 1 := by rintro rfl; simp at hz
    rw [dedekindZeta_rat hz, riemannZeta_eq_inv_sub_mul hz',
      mul_inv_cancel_left₀ (sub_ne_zero.mpr hz')]
  rw [heq, meromorphicZeta, riemannZeta_eq_inv_sub_mul hs, div_eq_mul_inv, mul_comm]

/-- 每个非平凡零点都位于开临界带内。 -/
theorem nontrivial_zero_in_strip (hz : riemannZeta s = 0)
    (hnt : ¬ ∃ n : ℕ, s = -2 * (n + 1)) : 0 < s.re ∧ s.re < 1 := by
  have hlt : s.re < 1 :=
    lt_of_not_ge fun h ↦ riemannZeta_ne_zero_of_one_le_re h hz
  refine ⟨lt_of_not_ge fun h ↦ ?_, hlt⟩
  have hzero : s ≠ 0 := by
    rintro rfl
    rw [riemannZeta_zero] at hz
    norm_num at hz
  have hone : 1 - s ≠ 0 := sub_ne_zero.mpr (by rintro rfl; simp at hlt)
  have hGamma : Complex.Gammaℝ s ≠ 0 := by
    intro hbad
    obtain ⟨_ | n, heq⟩ := Complex.Gammaℝ_eq_zero_iff.mp hbad
    · exact hzero (by simpa using heq)
    · exact hnt ⟨n, by simpa [neg_mul] using heq⟩
  rw [riemannZeta_def_of_ne_zero hzero, div_eq_zero_iff] at hz
  apply riemannZeta_ne_zero_of_one_le_re (s := 1 - s) (by simpa using h)
  rw [riemannZeta_def_of_ne_zero hone, completedRiemannZeta_one_sub,
    hz.resolve_right hGamma, zero_div]


/-- 关于临界线的断言推出 Mathlib 对黎曼猜想的表述。 -/
theorem CriticalLine.riemannHypothesis (h : CriticalLine) : RiemannHypothesis := by
  obtain ⟨g, hg, hg1, hgeq, hgz⟩ := h ℚ
  have hcont : IsContinuation ℚ g := ⟨hg, hg1, hgeq⟩
  intro s hz hnt hs
  obtain ⟨h0, h1⟩ := nontrivial_zero_in_strip hz hnt
  apply hgz s h0 h1
  rw [← meromorphicZeta_zero_iff hs, hcont.meromorphicZeta_eq_riemannZeta hs, hz]

end OAI.NumberTheory.ExtendedRiemannHypothesis
