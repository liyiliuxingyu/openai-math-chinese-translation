module
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
public import Mathlib

/-! # 无穷位处的系数为曲线周期的子空间定理 -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open KaehlerDifferential

local notation "ℚ̄" => algebraicClosure ℚ ℂ

/-- 沿路径的迭代积分，其中每个一次微分形式都是形如 f dg 的项的有限和。 -/
def iteratedIntegral {A : Type} (c : ℝ → A → ℂ) : List (List (A × A)) → ℝ → ℂ
  | [], _ => 1
  | ω :: l, t => ∫ s in (0 : ℝ)..t,
      (ω.map fun p => c s p.1 * deriv (fun u => c u p.2) s).sum * iteratedIntegral c l s

/-- 在代数数域上的光滑仿射曲线上，沿端点为代数点的分段 C¹ 路径
取迭代积分，由这些积分在代数数域上生成的域。 -/
def curvePeriodField : IntermediateField ℚ̄ ℂ :=
  IntermediateField.adjoin ℚ̄ {z | ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℚ̄ A)
    (_ : Algebra.Smooth ℚ̄ A) (c : ℝ → A →ₐ[ℚ̄] ℂ),
    Module.rankAtStalk (R := A) Ω[A⁄ℚ̄] = 1 ∧
    (∀ f, ContinuousOn (fun s => c s f) (Set.Icc 0 1)) ∧
    (∃ (n : ℕ) (t : ℕ → ℝ), t 0 = 0 ∧ t n = 1 ∧
      ∀ i, i < n → t i < t (i + 1) ∧
        ∀ f, ContDiffOn ℝ 1 (fun s => c s f) (Set.Icc (t i) (t (i + 1)))) ∧
    (∀ f, c 0 f ∈ ℚ̄) ∧ (∀ f, c 1 f ∈ ℚ̄) ∧
    ∃ l, z = iteratedIntegral (fun s => c s) l 1}

open NumberField IsDedekindDomain
open scoped Classical

local instance primeFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩

variable {K : Type} [Field K] [NumberField K]

/-- K 的有限位，以非零素理想为指标。 -/
abbrev FinitePrime (K : Type) [Field K] [NumberField K] := HeightOneSpectrum (𝓞 K)

def primeBelow (v : FinitePrime K) : Nat.Primes :=
  ⟨Ideal.absNorm (v.asIdeal.under ℤ), Nat.absNorm_under_prime _⟩

def localDegree (v : FinitePrime K) : ℕ :=
  v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ

/-- 延拓 ℚ 上通常的 p 进绝对值所得的绝对值。 -/
def finiteAbs (v : FinitePrime K) (x : K) : ℝ :=
  (FinitePlace.equivHeightOneSpectrum.symm v).val x ^ (localDegree v : ℝ)⁻¹

/-- 对所有位求和得到的绝对对数射影高度。 -/
def logHeight {d : Type} (x : d → K) : ℝ :=
  ∑ᶠ v : InfinitePlace K ⊕ FinitePrime K, Sum.elim
    (fun w => (w.mult : ℝ) / Module.finrank ℚ K * Real.log (⨆ i, w.val (x i)))
    (fun w => (localDegree w : ℝ) / Module.finrank ℚ K * Real.log (⨆ i, finiteAbs w (x i))) v

/-- 在数域上，若在所有无穷位和 S 中的有限位上取的归一化乘积足够小，
则相应的点必落在有限多个真子空间的并中。 -/
theorem projective_subspace (S : Finset (FinitePrime K)) (d : Type) [Fintype d]
    (hd : 2 ≤ Fintype.card d)
    (σ : InfinitePlace K → K →+* ℂ) (τ : ∀ v : S, K →+* PadicAlgCl (primeBelow v.val).val)
    (hσ : ∀ v x, ‖σ v x‖ = v.val x) (hτ : ∀ v x, ‖τ v x‖ = finiteAbs v.val x)
    (A : InfinitePlace K → Matrix d d ℂ)
    (B : ∀ v : S, Matrix d d (PadicAlgCl (primeBelow v.val).val))
    (ha : ∀ v, LinearIndependent ℂ (A v).row)
    (hb : ∀ v, LinearIndependent (PadicAlgCl (primeBelow v.val).val) (B v).row)
    (hA : ∀ v i j, A v i j ∈ curvePeriodField)
    (hB : ∀ v i j, IsAlgebraic ℚ (B v i j)) (ε : ℝ) (hε : 0 < ε) :
    ∃ U : Finset (Submodule K (d → K)), (∀ W ∈ U, W ≠ ⊤) ∧
      ∀ x : d → K, x ≠ 0 →
        (∏ v : InfinitePlace K, ∏ i, (‖(A v).mulVec (fun j => σ v (x j)) i‖ /
          (⨆ j, v.val (x j))) ^ ((v.mult : ℝ) / Module.finrank ℚ K)) *
        (∏ v : S, ∏ i, (‖(B v).mulVec (fun j => τ v (x j)) i‖ /
          (⨆ j, finiteAbs v.val (x j))) ^ ((localDegree v.val : ℝ) / Module.finrank ℚ K)) <
          Real.exp (-(Fintype.card d + ε) * logHeight x) →
        ∃ W ∈ U, x ∈ W := by
  sorry

/-- 对于整数向量，阈值为上确界范数的一个负次幂。
无穷位处的系数为曲线周期，有限位处的系数为代数数。 -/
theorem integer_subspace (S : Finset Nat.Primes) (d : Type) [Fintype d]
    (hd : 2 ≤ Fintype.card d) (A : Matrix d d ℂ) (B : ∀ p : S, Matrix d d (PadicAlgCl p.val.val))
    (ha : LinearIndependent ℂ A.row)
    (hb : ∀ p, LinearIndependent (PadicAlgCl p.val.val) (B p).row)
    (hA : ∀ i j, A i j ∈ curvePeriodField)
    (hB : ∀ p i j, IsAlgebraic ℚ (B p i j)) (ε : ℝ) (hε : 0 < ε) :
    ∃ U : Finset (Submodule ℚ (d → ℚ)), (∀ W ∈ U, W ≠ ⊤) ∧
      ∀ x : d → ℤ, x ≠ 0 →
        (∏ i, ‖A.mulVec (fun j => x j) i‖) *
          (∏ p : S, ∏ i, ‖(B p).mulVec (fun j => x j) i‖) ≤ ‖x‖ ^ (-ε) →
        ∃ W ∈ U, (fun j => (x j : ℚ)) ∈ W := by
  sorry

end OAI.NumberTheory.Transcendence.CurvePeriods
