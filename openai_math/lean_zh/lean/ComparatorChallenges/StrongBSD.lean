module
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
public import Mathlib

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.WeierstrassCurve

open OAI.AlgebraicGeometry _root_.WeierstrassCurve MeasureTheory

variable {R : Type*} [CommRing R] (W : WeierstrassCurve R) (x y : R) in
/-- 仿射坐标下不变微分的分母。 -/
def omegaDenom : R := 2 * y + W.a₁ * x + W.a₃

variable (W : WeierstrassCurve ℝ)

/-- 位于 `x` 上方的实点的 y 坐标。 -/
abbrev RealFiber (x : ℝ) := {y : ℝ // W.toAffine.Equation x y}

/-- 将 Weierstrass 微分的绝对值在一个纤维上求和。在切线竖直
的点处，约定相应的求和项为零。 -/
def omegaDensity (x : ℝ) : ℝ :=
  ∑' y : W.RealFiber x, |W.omegaDenom x y.val|⁻¹

/-- Weierstrass 微分的绝对值的积分。 -/
def omegaIntegral : ℝ := ∫ x, W.omegaDensity x ∂volume

end OAI.AlgebraicGeometry.WeierstrassCurve

namespace OAI.NumberTheory.EllipticCurve

open Filter Height
open scoped Topology

variable {k : Type*} [Field k] [DecidableEq k] (E : WeierstrassCurve k)

abbrev mordellWeilTorsion : Submodule ℤ E.toAffine.Point :=
  Submodule.torsion ℤ E.toAffine.Point

abbrev MordellWeilLattice := E.toAffine.Point ⧸ mordellWeilTorsion E

abbrev LatticeBilinearForm := MordellWeilLattice E →ₗ[ℤ] MordellWeilLattice E →ₗ[ℤ] ℝ

variable [AdmissibleAbsValues k]

/-- 对称性和有理点上 x 高度的归一化。 -/
def IsNeronTatePairing (b : LatticeBilinearForm E) : Prop :=
  (∀ x y, b x y = b y x) ∧ ∀ P : E.toAffine.Point,
    Tendsto (fun j : ℕ => ((2 ^ j : ℕ) • P).naiveHeight / 4 ^ j) atTop
      (𝓝 (b (Submodule.Quotient.mk P) (Submodule.Quotient.mk P)))

end OAI.NumberTheory.EllipticCurve

namespace OAI.NumberTheory.EllipticCurve.TateShafarevich

open IsDedekindDomain NumberField WeierstrassCurve.Affine
open scoped Classical NumberField

universe u

variable {k : Type u} [Field k] (E : WeierstrassCurve k)

/-- 无论如何选取代数闭包之间的嵌入，限制所得的余循环
在 `L` 上都是余边界。 -/
def IsCoboundaryOver
    (z : Gal(AlgebraicClosure k/k) → (E.toAffine.baseChange (AlgebraicClosure k)).Point)
    (L : Type u) [Field L] [Algebra k L] : Prop :=
  ∀ j : AlgebraicClosure k →ₐ[k] AlgebraicClosure L,
    ∃ P : (E.toAffine.baseChange (AlgebraicClosure L)).Point,
      ∀ (σ : Gal(AlgebraicClosure L/L)) (τ : Gal(AlgebraicClosure k/k)),
        (∀ x, j (τ x) = σ (j x)) →
        Point.map j (z τ) = Point.map (σ.toAlgHom.restrictScalars k) P - P

/-- 在每个素位处都局部平凡的连续余循环。 -/
def IsLocallyTrivialCocycle [NumberField k]
    (z : Gal(AlgebraicClosure k/k) → (E.toAffine.baseChange (AlgebraicClosure k)).Point) : Prop :=
  IsLocallyConstant z ∧
  (∀ σ τ, z (σ * τ) = z σ + Point.map σ.toAlgHom (z τ)) ∧
  (∀ v : InfinitePlace k, IsCoboundaryOver E z v.Completion) ∧
  ∀ v : HeightOneSpectrum (𝓞 k), IsCoboundaryOver E z (v.adicCompletion k)

/-- 局部平凡的 Galois 余循环模去整体余边界。 -/
def LocallyTrivialClasses [NumberField k] : Type u :=
  Quot fun z w : {z // IsLocallyTrivialCocycle E z} =>
    ∃ P : (E.toAffine.baseChange (AlgebraicClosure k)).Point,
      ∀ σ, z.val σ - w.val σ = Point.map σ.toAlgHom P - P

end OAI.NumberTheory.EllipticCurve.TateShafarevich

namespace OAI.ArithmeticGeometry.WeierstrassCurve.IntegralEquation

open IsLocalRing _root_.WeierstrassCurve
open scoped Classical

section Reduction

variable {R : Type*} [CommRing R] [IsLocalRing R] (M : WeierstrassCurve R)
  (K : Type*) [Field K] [Algebra R K]

/-- 判断一个点是否属于非奇异约化子群的逐点判据。 -/
def HasNonsingularReduction : (M.baseChange K).toAffine.Point → Prop
  | .zero => True
  | .some x y _ =>
    ∀ X Y : R, algebraMap R K X = x → algebraMap R K Y = y →
      (M.map (residue R)).toAffine.Nonsingular (residue R X) (residue R Y)

/-- 约化非奇异的点构成指数为 `n` 的子群。 -/
def HasNonsingularReductionIndex (n : ℕ) : Prop :=
  ∃ H : AddSubgroup (M.baseChange K).toAffine.Point,
    (∀ P, P ∈ H ↔ HasNonsingularReduction M K P) ∧ H.index = n

end Reduction

variable {R : Type*} {K : Type*} [CommRing R] [Field K] [Algebra R K]
  [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K]

/-- `E` 的一个在 `R` 上整且极小的方程。 -/
def IsMinimalFor (M : WeierstrassCurve R) (E : WeierstrassCurve K) : Prop :=
  (M.baseChange K).IsMinimal R ∧ ∃ C : VariableChange K, C • E = M.baseChange K

end OAI.ArithmeticGeometry.WeierstrassCurve.IntegralEquation

namespace OAI.NumberTheory.EllipticCurve.Rational

open WeierstrassCurve
open OAI.ArithmeticGeometry.WeierstrassCurve.IntegralEquation
  (IsMinimalFor HasNonsingularReductionIndex)

variable (E : WeierstrassCurve ℚ) in
/-- 该方程在 ℤ 上整且在每个 ℤₚ 上极小。 -/
def IsGloballyMinimal : Prop :=
  E.IsIntegral ℤ ∧ ∀ (p : ℕ) [Fact p.Prime], (E.baseChange (Padic p)).IsMinimal (PadicInt p)

/-- 每个条目给出相应素数处某个极小方程的
非奇异约化子群的指数。 -/
def HasTamagawaNumbers (E : WeierstrassCurve ℚ) (c : Nat.Primes → ℕ) : Prop :=
  ∀ p : Nat.Primes,
    letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
    ∃ M : WeierstrassCurve (PadicInt p), IsMinimalFor M (E.baseChange (Padic p)) ∧
      HasNonsingularReductionIndex M (Padic p) (c p)

end OAI.NumberTheory.EllipticCurve.Rational

namespace OAI.NumberTheory.EllipticCurve.BSD

open OAI.AlgebraicGeometry Rational TateShafarevich

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]

/-- ℚ 上的强 Birch–Swinnerton-Dyer 猜想。算术数据存在，且无论如何选取极小方程和格基，
首项系数公式均成立。
周期计及全部实点。配对使用与 `2[0]` 对应的高度。 -/
theorem strong_bsd :
    let r := Module.finrank ℤ E.toAffine.Point
    let Continues (L : ℂ → ℂ) := Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s
    Module.Finite ℤ E.toAffine.Point ∧
    Finite (mordellWeilTorsion E) ∧
    Finite (LocallyTrivialClasses E) ∧
    Nonempty (Module.Basis (Fin r) ℤ (MordellWeilLattice E)) ∧
    (∃! b, IsNeronTatePairing E b) ∧
    (∃ C : WeierstrassCurve.VariableChange ℚ, IsGloballyMinimal (C • E)) ∧
    (∃! c, HasTamagawaNumbers E c) ∧
    (∀ c, HasTamagawaNumbers E c → {p | c p ≠ 1}.Finite ∧ ∀ p, 0 < c p) ∧
    (∃! L, Continues L) ∧
    ∀ L, Continues L → analyticOrderAt L 1 = r ∧
      ∀ C : WeierstrassCurve.VariableChange ℚ, IsGloballyMinimal (C • E) →
      ∀ c, HasTamagawaNumbers E c →
      ∀ b, IsNeronTatePairing E b →
      ∀ e : Module.Basis (Fin r) ℤ (MordellWeilLattice E),
        let Ω := ((C • E).baseChange ℝ).omegaIntegral
        let R := (Matrix.of fun i j => b (e i) (e j)).det
        iteratedDeriv r L 1 / r.factorial =
          ((Ω * R * Nat.card (LocallyTrivialClasses E) * (∏ᶠ p, c p : ℕ) /
            (Nat.card (mordellWeilTorsion E) : ℝ) ^ 2 : ℝ) : ℂ) := by
  sorry

end OAI.NumberTheory.EllipticCurve.BSD

end
