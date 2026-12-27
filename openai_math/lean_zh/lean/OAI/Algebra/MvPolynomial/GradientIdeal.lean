module
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.RingTheory.MvPolynomial.Ideal

/-!
# 由偏导数生成的理想

取梯度理想与系数变换可交换。对于次数为 `d` 的齐次多项式，
其梯度理想包含在原点的理想的第 `(d - 1)` 次幂中。
-/

namespace OAI.Algebra.MvPolynomial

@[expose] public noncomputable section

open _root_.MvPolynomial

variable {ι R S : Type*} [CommSemiring R] (p : MvPolynomial ι R)

def gradientIdeal : Ideal (MvPolynomial ι R) :=
  Ideal.span (Set.range fun i => pderiv i p)

theorem pderiv_mem_gradientIdeal (i : ι) : pderiv i p ∈ gradientIdeal p :=
  Ideal.subset_span ⟨i, rfl⟩

theorem map_gradientIdeal [CommSemiring S] (f : R →+* S) :
    Ideal.map (map f) (gradientIdeal p) = gradientIdeal (map f p) := by
  simp only [gradientIdeal, Ideal.map_span, ← Set.range_comp', pderiv_map]

theorem map_gradientIdeal_aeval [CommSemiring S] [Algebra R S] (x : ι → S) :
    Ideal.map (aeval x) (gradientIdeal p) =
      Ideal.span (Set.range fun i => aeval x (pderiv i p)) := by
  rw [gradientIdeal, Ideal.map_span, ← Set.range_comp']

variable {p}

theorem mem_pow_idealOfVars_of_isHomogeneous {d : ℕ} (hp : p.IsHomogeneous d) :
    p ∈ idealOfVars ι R ^ d := by
  rw [mem_pow_idealOfVars_iff]
  intro m hm
  rw [Finsupp.degree_eq_weight_one]
  exact (hp (mem_support_iff.mp hm)).symm.le

theorem gradientIdeal_le_pow_idealOfVars {d : ℕ} (hp : p.IsHomogeneous d) :
    gradientIdeal p ≤ idealOfVars ι R ^ (d - 1) := by
  rw [gradientIdeal, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  exact mem_pow_idealOfVars_of_isHomogeneous hp.pderiv

end

end OAI.Algebra.MvPolynomial
