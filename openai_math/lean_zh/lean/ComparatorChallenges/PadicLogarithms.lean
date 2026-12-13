module
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
public import Mathlib

@[expose] public noncomputable section

namespace PadicComplex

/-- 归一化的 p 进对数把非零元素的乘积映为各自对数之和，
在 1 附近与通常的级数相符，且在 `p` 和 `0` 处取值为零。 -/
structure IsLog (p : ℕ) {K : Type*} [NormedField K] (f : K → K) : Prop where
  at_zero : f 0 = 0
  mul {x y : K} : x ≠ 0 → y ≠ 0 → f (x * y) = f x + f y
  at_p : f p = 0
  series {x : K} : ‖x‖ < 1 →
    HasSum (fun n : ℕ => (-1) ^ n * x ^ (n+1) / ((n : K) + 1)) (f (1+x))

/-- `ℂ_[p]` 上归一化的 p 进对数。 -/
def log {p : ℕ} [Fact p.Prime] : ℂ_[p] → ℂ_[p] :=
  Classical.epsilon (IsLog p)

/-- p 进指数函数的收敛半径。 -/
def expRadius (p : ℕ) : ℝ :=
  (p : ℝ) ^ (-1 / ((p : ℝ) - 1))

end PadicComplex

namespace OAI.NumberTheory.Transcendence.PadicLogarithms

open PadicComplex MvPolynomial

attribute [local instance 2000] Valued.completable

/-- 在 Cp 中实现的代数数域。 -/
abbrev cpAlg (p : ℕ) [Fact p.Prime] := algebraicClosure ℚ ℂ_[p]

/-- 若代数数的 p 进对数在有理数域上线性无关，则它们代数无关。 -/
theorem algebraicIndependent_logarithms :
  ∀ (p : ℕ) [Fact p.Prime] (ι : Type) (a : ι → ℂ_[p]),
    (∀ i, a i ≠ 0) → (∀ i, IsAlgebraic ℚ (a i)) → LinearIndependent ℚ (log ∘ a) →
    AlgebraicIndependent (cpAlg p) (log ∘ a) := by
  sorry

/-- 模去 `p` 的整数次幂的各次根后所得的乘法关系，生成对数之间的全部多项式关系。 -/
theorem logarithmRelationIdeal :
  ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] (a : ι → ℂ_[p]),
    (∀ i, a i ≠ 0) → (∀ i, IsAlgebraic ℚ (a i)) →
    RingHom.ker (aeval (R := cpAlg p) (log ∘ a)) =
      Ideal.span {A | ∃ n : ι → ℤ, A = ∑ i : ι, (n i : MvPolynomial ι (cpAlg p)) * X i ∧
        ∃ m : ℕ, 0 < m ∧ ∃ z : ℤ, (∏ i, a i ^ n i)^m = (p : ℂ_[p]) ^ z} := by
  sorry

/-- 非零多项式在一组线性无关的对数处取值的定量估计。 -/
theorem logarithmMeasure :
  ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Finite ι] (a : ι → ℂ_[p]),
    (∀ i, a i ≠ 0) → (∀ i, IsAlgebraic ℚ (a i)) → LinearIndependent ℚ (log ∘ a) →
    ∀ k : ℕ, 2 ≤ k → ∃ C > (0 : ℝ), ∃ H₀ : ℝ, ∀ H : ℝ, H₀ ≤ H →
      ∀ A : MvPolynomial ι ℤ, A ≠ 0 → A.totalDegree ≤ k → (∀ m, ‖A.coeff m‖ ≤ H) →
        aeval (log ∘ a) A ≠ 0 ∧
        -Real.logb 2 ‖aeval (log ∘ a) A‖ ≤ (2 : ℝ) ^ (Real.logb 2 H ^ C) := by
  sorry

/-- p 进四指数猜想。 -/
theorem fourExponentials :
  ∀ (p : ℕ) [Fact p.Prime] (x y : Fin 2 → ℂ_[p]),
    LinearIndependent ℚ x → LinearIndependent ℚ y →
    (∀ i j, ‖x i * y j‖ < expRadius p) →
    ∃ i j, Transcendental ℚ (NormedSpace.exp (x i * y j)) := by
  sorry

open NumberField

-- 对单位群模去挠子群所得的 ℤ-模，使用加法群实例。
attribute [local instance 2000] AddCommGroup.toAddCommMonoid

/-- 任意一组基本单位的 Leopoldt 猜想。

基本单位的像构成单位群模去挠子群所得商群的一组基。 -/
theorem leopoldt :
  ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime]
    (ι : Type) [Fintype ι] (ε : ι → (𝓞 F)ˣ)
    (B : Module.Basis ι ℤ (Additive ((𝓞 F)ˣ ⧸ Units.torsion F))),
    (∀ i, Additive.ofMul (QuotientGroup.mk (ε i)) = B i) →
    (Matrix.of fun (σ : F →ₐ[ℚ] ℂ_[p]) i => log (σ (ε i))).rank = Units.rank F := by
  sorry

/-- 数域中位于给定有理素数上方的各有限素位。 -/
abbrev PrimeAbove (F : Type) [Field F] [NumberField F] (p : ℕ) :=
  {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) // (p : 𝓞 F) ∈ v.asIdeal}

open Classical in
/-- p-单位的各局部范数的对数所组成的向量张成坐标和为零的超平面。 -/
theorem grossKuzmin_localNormLog (F : Type) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] (x : PrimeAbove F p → ℚ_[p]) :
    let logNorm (u : F) (v : PrimeAbove F p) : ℚ_[p] :=
      Classical.epsilon fun y =>
        algebraMap ℚ_[p] ℂ_[p] y =
          ∑ᶠ σ : F →+* ℂ_[p],
            if ∀ a : 𝓞 F, ‖σ (a : F)‖ < 1 ↔ a ∈ v.val.asIdeal then
              PadicComplex.log (σ u)
            else 0
    x ∈ Submodule.span ℚ_[p] (Set.range
      (fun u : (Algebra.adjoin (𝓞 F) {(p : F)⁻¹})ˣ => logNorm (u.val : F))) ↔
    ∑ᶠ v, x v = 0 := by
  sorry

end OAI.NumberTheory.Transcendence.PadicLogarithms
