module
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
public import Mathlib
import OAI.NumberTheory.Transcendence.CurvePeriods.PolynomialApproximation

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

private theorem integral_eq {A : Type} [CommRing A] [Algebra qbar A]
    (c : ℝ → Sol (algebraMap qbar ℂ) A) (l : List (List (A × A))) (t : ℝ) :
    iteratedIntegral (fun s => c s) l t = Curves.wordIntegral (Curves.pullCoeff c) l t := by
  induction l generalizing t with
  | nil => rw [iteratedIntegral, Curves.wordIntegral]
  | cons ω l ih =>
    simp only [iteratedIntegral, Curves.wordIntegral, ih]
    rfl

private theorem curvePeriodField_eq : curvePeriodField = Curves.periodField := by
  unfold curvePeriodField Curves.periodField
  congr 1
  ext z
  constructor
  · rintro ⟨A, hA, ha, hs, c, hr, hc, ht, h₀, h₁, l, rfl⟩
    let γ : ℝ → Sol (algebraMap qbar ℂ) A := fun s => Sol.equivAlgHom.symm (c s)
    refine ⟨A, hA, ha, { toSmooth := hs, rankAtStalk := hr }, γ,
      ⟨?_, ht⟩, h₀, h₁, l, integral_eq γ l 1⟩
    exact Sol.isEmbedding.isInducing.continuousOn_iff.mpr (continuousOn_pi.mpr hc)
  · rintro ⟨A, hA, ha, hs, c, ⟨hc, ht⟩, h₀, h₁, l, rfl⟩
    refine ⟨A, hA, ha, hs.toSmooth, fun s => Sol.equivAlgHom (c s), hs.rankAtStalk,
      ?_, ht, h₀, h₁, l, (integral_eq c l 1).symm⟩
    exact continuousOn_pi.mp (Sol.isEmbedding.isInducing.continuousOn_iff.mp hc)

open Filter Polynomial

/-- 曲线周期域中的每个无理实数的无理性指数均为 2。 -/
theorem irrationality_exponent (ξ : ℝ) (hξ : (ξ : ℂ) ∈ curvePeriodField) (hi : Irrational ξ) :
    (⨆ w : ℝ, ⨆ (_ : ∃ᶠ n : ℕ in atTop, ∃ m : ℤ,
      ξ ≠ m / n ∧ |ξ - m / n| < n ^ (-w)), (w : EReal)) = 2 := by
  rw [curvePeriodField_eq] at hξ
  exact real_curve_period_approximation.irrational ξ (mem_periodReal.mpr hξ) hi

/-- 当 P 遍历次数至多为 d、系数范数至多为 H 的非零整系数多项式时，
|P(ξ)| 的最小值为 H^(-d + o(1))。 -/
theorem polynomial_approximation (ξ : ℝ) (hξ : (ξ : ℂ) ∈ curvePeriodField)
    (ht : Transcendental ℚ ξ) (d : ℕ) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ H : ℝ in atTop,
      (∀ P : ℤ[X], P ≠ 0 → P.natDegree ≤ d → P.supNorm ≤ H →
        H ^ (-(d : ℝ) - ε) ≤ |aeval ξ P|) ∧
      ∃ P : ℤ[X], P ≠ 0 ∧ P.natDegree ≤ d ∧ P.supNorm ≤ H ∧
        |aeval ξ P| ≤ H ^ (-(d : ℝ) + ε) := by
  rw [curvePeriodField_eq] at hξ
  have he (P : ℤ[X]) : ‖aeval (ξ : ℂ) P‖ = |aeval ξ P| := by
    have h : aeval (ξ : ℂ) P = (aeval ξ P : ℝ) :=
      aeval_algHom_apply (IsScalarTower.toAlgHom ℤ ℝ ℂ) ξ P
    rw [h, Complex.norm_real, Real.norm_eq_abs]
  have hx := real_curve_period_approximation.headline ξ (mem_periodReal.mpr hξ) ht
  have h := (hx.poly d hd).minResult
  filter_upwards [h.asymptotic ε hε] with H hH
  obtain ⟨lo, P, ⟨hp, hdeg⟩, hn, hi⟩ := hH
  constructor
  · intro Q hQ hQd hQn
    rw [← he]
    exact lo Q ⟨hQ, hQd⟩ hQn
  · exact ⟨P, hp, hdeg, hn, (he P).symm.le.trans hi⟩

/-- 以不超过 H 的公分母对 ξ, …, ξ^d 作最佳同时逼近，
将误差乘以该公分母后，所得值为 H^(-1/d + o(1))。 -/
theorem simultaneous_approximation (ξ : ℝ) (hξ : (ξ : ℂ) ∈ curvePeriodField)
    (ht : Transcendental ℚ ξ) (d : ℕ) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ H : ℝ in atTop,
      (∀ q : ℤ, 1 ≤ q → (q : ℝ) ≤ H → ∀ p : Fin d → ℤ,
        H ^ (-(1 / (d : ℝ)) - ε) ≤ ‖fun i : Fin d => (q : ℝ) * ξ ^ (i.val + 1) - p i‖) ∧
      ∃ (q : ℤ) (p : Fin d → ℤ), 1 ≤ q ∧ (q : ℝ) ≤ H ∧
        ‖fun i : Fin d => (q : ℝ) * ξ ^ (i.val + 1) - p i‖ ≤ H ^ (-(1 / (d : ℝ)) + ε) := by
  rw [curvePeriodField_eq] at hξ
  have hx := real_curve_period_approximation.headline ξ (mem_periodReal.mpr hξ) ht
  have h := hx.simultaneous d hd
  filter_upwards [h.minResult.asymptotic ε hε] with H hH
  obtain ⟨lo, q, hq, hqH, hi⟩ := hH
  constructor
  · intro r hr hrH p
    exact (lo r hr hrH).trans ((h.least r).2 (Set.mem_range_self p))
  · obtain ⟨p, hp⟩ := (h.least q).1
    exact ⟨q, p, hq, hqH, hp.le.trans hi⟩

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

private theorem logHeight_eq {d : Type} (x : d → K) : logHeight x = projHt x := by
  let e : InfinitePlace K ⊕ FinitePrime K ≃ Arith.Place K :=
    { toFun := Sum.elim Arith.Place.inf Arith.Place.fin
      invFun := fun v => match v with
        | .inf w => .inl w
        | .fin w => .inr w
      left_inv := fun v => by cases v <;> rfl
      right_inv := fun v => by cases v <;> rfl }
  rw [projHt, ← finsum_comp_equiv e]
  exact finsum_congr fun v => by cases v <;> rfl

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
  rw [curvePeriodField_eq] at hA
  let T : Marks K := ⟨S⟩
  let emb : ∀ v : T, K →+* Arith.closureAt v.val.base := T.elim σ τ
  let L : ∀ v : T, Matrix d d (Arith.closureAt v.val.base) := T.elim A B
  have he : ∀ v x, ‖emb v x‖ = v.val.abv x := T.elim hσ hτ
  have hl : ∀ v : T, LinearIndependent (Arith.closureAt v.val.base) (L v).row :=
    T.elim ha hb
  have hc : ∀ (v : T) i j, L v i j ∈ coeffFieldAt PeriodComplex v.val.base :=
    T.elim (fun v i j => mem_periodComplex.mpr (hA v i j))
      (fun v i j => show B v i j ∈ algebraicClosure ℚ (PadicAlgCl (primeBelow v.val).val) from
        mem_algebraicClosure_iff.mpr (hB v i j))
  obtain ⟨U, hu, covered⟩ :=
    curve_period_subspace_theorem K T d hd emb he L hl hc ε hε
  refine ⟨U, hu, fun x hx h => covered x hx ?_⟩
  rw [normalizedProduct, T.prod, ← logHeight_eq]
  exact h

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
  rw [curvePeriodField_eq] at hA
  exact curve_period_subspace_theorem_int S d hd A B ha hb
    (fun i j => mem_periodComplex.mpr (hA i j))
    (fun p i j => mem_algebraicClosure_iff.mpr (hB p i j)) ε hε

end OAI.NumberTheory.Transcendence.CurvePeriods
