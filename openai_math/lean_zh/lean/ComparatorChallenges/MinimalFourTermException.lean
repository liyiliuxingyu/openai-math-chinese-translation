module
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
public import Mathlib

@[expose] public noncomputable section

namespace OAI.NumberTheory.Vojta

def normalizedLogDiscriminant (F : Type) [Field F] [NumberField F] : ℝ :=
  Real.log |NumberField.discr F| / Module.finrank ℚ F

namespace Unbounded

open NumberField IsDedekindDomain

/-- 基域代价 Bᵤ(F)。 -/
def cost (u : ℝ) (F : Type) [Field F] [NumberField F] : ℝ :=
  (Module.finrank ℚ F : ℝ) ^ u * (1 + normalizedLogDiscriminant F)

variable {ι E : Type} [Field E] [NumberField E]

open Classical in
/-- 对各坐标的赋值不全相等的每个素位，对数根基只计入一次，
权为该素位范数的对数除以数域的绝对次数。 -/
def radical (a : ι → E) : ℝ :=
  ∑ᶠ v : HeightOneSpectrum (𝓞 E),
    if ∀ i j, v.valuation E (a i) = v.valuation E (a j)
    then 0 else Real.log (Ideal.absNorm v.asIdeal) / Module.finrank ℚ E

end Unbounded

end OAI.NumberTheory.Vojta

/-! ### 代数数与射影高度 -/

namespace OAI.NumberTheory.Transcendence

/-- ℂ 中的代数数。类型可写作 `↥qbar`，也可简写为 `qbar`。 -/
abbrev qbar : IntermediateField ℚ ℂ :=
  algebraicClosure ℚ ℂ

namespace Arith

variable {K ι : Type*} [Field K] [CharZero K]

/-- 该族在 ℚ 上生成的域的次数（次数无限时返回 0）。 -/
def jointDegree (x : ι → K) : ℕ :=
  Module.finrank ℚ (IntermediateField.adjoin ℚ (Set.range x))

open Classical in
/-- 绝对对数射影高度。先在各分量生成的域上计算 Mathlib 中定义的高度，
再除以这个域的次数。若所有分量均为零，
则规定高度为 0。 -/
def projectiveHeight (x : ι → K) : ℝ :=
  let F := IntermediateField.adjoin ℚ (Set.range x)
  if h : (Set.range x).Finite ∧ NumberField F then
    letI : NumberField F := h.2
    let y : ι → F := fun i ↦ ⟨x i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
    Height.logHeight y / jointDegree x
  else 0

end Arith

/-! ### 系数与多项式的编码 -/

namespace Effective

-- 使用与系数解码器相同的特征零实例。
local instance (priority := 2000) realCharZero : CharZero ℝ := inferInstance

local instance (priority := 2000) realAlgebraicFieldSubsemiring :
    SubsemiringClass (IntermediateField ℚ ℝ) ℝ := inferInstance

open scoped Classical

/-- 有理数的分子与分母。分母为零时解码为零。 -/
abbrev RatCode := ℤ × ℕ

def decodeRat (z : RatCode) : ℚ := z.1 / (z.2 : ℚ)

/-- 按次数升序排列的有理系数多项式，以及一个开区间的两个有理端点，
该开区间恰好隔离出一个实代数根。
无效编码解码为零。 -/
abbrev AlgCode := List RatCode × RatCode × RatCode

abbrev ComplexCode := AlgCode × AlgCode

open Polynomial in
def decodeCoeff (l : List RatCode) : Polynomial ℚ :=
  l.foldr (fun z p => C (decodeRat z) + X * p) 0

def AlgCode.describes (z : AlgCode) (x : ℝ) : Prop :=
  (decodeRat z.2.1 : ℝ) < x ∧ x < (decodeRat z.2.2 : ℝ) ∧
    Polynomial.aeval x (decodeCoeff z.1) = 0

def decodeAlg (z : AlgCode) : algebraicClosure ℚ ℝ :=
  if h : ∃! x : algebraicClosure ℚ ℝ, z.describes x then
    h.exists.choose
  else 0

attribute [local instance high] NormedField.toNormedCommRing Real.normedCommRing

open Polynomial in
theorem I_mem_qbar : Complex.I ∈ qbar := by
  apply mem_algebraicClosure_iff.mpr
  refine ⟨X ^ 2 + 1, ?_, ?_⟩
  · intro h
    simpa using congrArg (eval (0 : ℚ)) h
  · simp

def mkAlgComplex (x y : algebraicClosure ℚ ℝ) : qbar :=
  ⟨⟨x, y⟩, by
    have h (z : algebraicClosure ℚ ℝ) : ((z : ℝ) : ℂ) ∈ qbar :=
      mem_algebraicClosure_iff.mpr
        ((mem_algebraicClosure_iff.mp z.property).isIntegral.map Complex.ofRealAm).isAlgebraic
    rw [Complex.mk_eq_add_mul_I]
    exact qbar.add_mem (h x) (qbar.mul_mem (h y) I_mem_qbar)⟩

def decodeComplex (z : ComplexCode) : qbar := mkAlgComplex (decodeAlg z.1) (decodeAlg z.2)

/-- 各项之和。每项给出一个变量指标列表（用重复指标表示幂）
和一个系数编码。若某指标越界，则相应变量取值为零
（即该项不再有贡献）。 -/
abbrev PolyCode (α : Type) := List (List ℕ × α)

open MvPolynomial in
def decodePoly {α : Type} {R : Type*} [CommSemiring R] (dec : α → R) (n : ℕ)
    (l : PolyCode α) : MvPolynomial (Fin n) R :=
  (l.map fun p => C (dec p.2) *
    (p.1.map fun i => if h : i < n then X (⟨i, h⟩ : Fin n) else 0).prod).sum

end Effective

end OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Vojta.Unbounded.Four

/-! ### 四项平面曲线 -/

open OAI.NumberTheory.Transcendence

-- 与代数数及其多项式环所用的实例保持一致。
attribute [local instance high] SubsemiringClass.instCharZero instIsDomain

/-- 复代数数的类型。 -/
abbrev AlgebraicNumbers : Type := qbar

/-- 固定的代数闭包。 -/
def K : Type := AlgebraicNumbers

@[implicit_reducible, no_expose] def dataK : Field K := (inferInstance : Field qbar)
instance : Field K := dataK
instance : CharZero K := (inferInstance : CharZero qbar)
@[no_expose] def toQbar : K ≃ₐ[ℚ] qbar := AlgEquiv.refl

abbrev Poly := MvPolynomial (Fin 2) K

def coords {R : Type} [CommRing R] (x : Fin 2 → R) : Fin 4 → R :=
  ![1, x 0, x 1, -1 - x 0 - x 1]

def U (x : Fin 2 → K) : Prop :=
  ∀ i, coords x i ≠ 0

def locus (p : Poly) : Set (Fin 2 → K) :=
  {x | U x ∧ MvPolynomial.eval x p = 0}

structure PlaneCurve (p : Poly) : Prop where
  irr : Irreducible p
  monic : MonomialOrder.lex.leadingCoeff p = 1
  meets : (locus p).Nonempty

/-- 与 U 相交的不可约平面曲线，配以归一化方程。 -/
structure Curve where
  poly : Poly
  valid : PlaneCurve poly

/-- 平面曲线的次数。 -/
def Curve.m (s : Curve) : ℕ := s.poly.totalDegree

namespace Curve

variable (s : Curve)

def ideal : Ideal Poly := Ideal.span {s.poly}

instance : s.ideal.IsPrime := by
  let _ : IsPrincipalIdealRing K := DivisionSemiring.isPrincipalIdealRing K
  exact (Ideal.span_singleton_prime s.valid.irr.ne_zero).mpr s.valid.irr.prime

abbrev CoordRing := Poly ⧸ s.ideal

/-- 坐标环的分式域。 -/
@[no_expose] def Fn := FractionRing s.CoordRing

/-- 平面曲线坐标环的分式环上的域结构。 -/
abbrev coordinateFractionField : Field (FractionRing s.CoordRing) :=
  inferInstance

@[no_expose] instance : Field s.Fn := s.coordinateFractionField
@[no_expose] instance : Algebra K s.Fn := by
  change Algebra K (FractionRing s.CoordRing)
  infer_instance
@[no_expose] instance : Algebra s.CoordRing s.Fn := by
  change Algebra s.CoordRing (FractionRing s.CoordRing)
  infer_instance
/-- 仿射坐标图的坐标函数。 -/
def χ (i : Fin 2) : s.Fn :=
  algebraMap s.CoordRing s.Fn (Ideal.Quotient.mk _ (MvPolynomial.X i))

/-- 四个坐标函数。 -/
def f : Fin 4 → s.Fn := coords s.χ

end Curve

/-! ### 亏格与边界处的位 -/

section

variable {F : Type} [Field F] [Algebra K F]

variable (F)

/-- 非零元素上的赋值，约定它在零处取零，以此延拓到全域。 -/
structure Place where
  ord : F → ℤ
  ord_zero : ord 0 = 0
  ord_mul {x y} : x ≠ 0 → y ≠ 0 → ord (x * y) = ord x + ord y
  min_ord_le {x y} : x + y ≠ 0 → min (ord x) (ord y) ≤ ord (x + y)
  ord_algebraMap (a : K) : ord (algebraMap K F a) = 0
  exists_ord_one : ∃ z, ord z = 1

abbrev Divisor := Place F →₀ ℤ

variable {F}

/-- 次数（除子的各系数之和）。 -/
def deg : Divisor F →+ ℤ :=
  Finsupp.liftAddHom fun _ => AddMonoidHom.id _

/-- Riemann 空间。 -/
def space (D : Divisor F) : Submodule K F where
  carrier := {x | x = 0 ∨ ∀ P, -D P ≤ P.ord x}
  zero_mem' := .inl rfl
  add_mem' := by
    intro x y hx hy
    rcases hx with rfl | hx
    · rwa [zero_add]
    rcases hy with rfl | hy
    · rw [add_zero]; exact .inr hx
    by_cases h : x + y = 0
    · exact .inl h
    exact .inr fun P => (le_min (hx _) (hy _)).trans (P.min_ord_le h)
  smul_mem' := by
    intro a x hx
    rw [Algebra.smul_def]
    by_cases h : algebraMap K F a * x = 0
    · exact .inl h
    obtain ⟨ha, hx'⟩ := mul_ne_zero_iff.mp h
    refine Or.inr fun P => ?_
    rw [P.ord_mul ha hx', P.ord_algebraMap, zero_add]
    exact (Or.resolve_left hx hx') P

def ell (D : Divisor F) : ℕ :=
  Module.finrank K (space D)

/-- 用最大亏量定义亏格。 -/
def genus (F : Type) [Field F] [Algebra K F] : ℕ :=
  ⨆ D : Divisor F, (deg D + 1 - (ell D : ℤ)).toNat

end

variable {F ι : Type} [Field F] [Algebra K F]

/-- 映入至少一个坐标超平面的位。 -/
def marks (x : ι → F) : Set (Place F) :=
  {P | ∃ i j, P.ord (x i) ≠ P.ord (x j)}

/-! ### 最小例外集 -/

/-- 若 E 是数域，则须配合 `[NumberField E]` 使用。 -/
abbrev Num := IntermediateField ℚ K

/-- 绝对对数射影高度。 -/
abbrev hgt {ι : Type} (x : ι → K) : ℝ := OAI.NumberTheory.Transcendence.Arith.projectiveHeight x

open Classical in
/-- E 中的对数根基，供定义在 E 上的元组使用。 -/
def rad (E : Num) [NumberField E] {ι : Type} (x : ι → K) : ℝ :=
  if h : ∀ i, x i ∈ E then radical (fun i => (⟨x i, h i⟩ : E)) else 0

/-- 正规化曲线的亏格。 -/
def Curve.g (s : Curve) : ℕ := genus s.Fn

/-- 正规化曲线上位于边界上方的不同几何点的个数。 -/
def Curve.r (s : Curve) : ℕ := (marks s.f).ncard

/-- 两个判定条件都允许等号成立。 -/
def Box (c : ℝ) (s : Curve) : Prop :=
  s.g = 0 ∧ (s.m : ℝ) ≥ c * ((s.r : ℝ) - 2) ∨
  s.g = 1 ∧ (s.m : ℝ) ≥ c * (s.r : ℝ)

/-- 通过判定的归一化方程。 -/
def bad (c : ℝ) : Set Poly :=
  {p | ∃ s : Curve, Box c s ∧ s.poly = p}

/-- U 中所有例外曲线的并集。 -/
def exceptional (c : ℝ) : Set (Fin 2 → K) :=
  ⋃ p ∈ bad c, locus p

def equation (c : ℝ) : Poly := ∏ᶠ p ∈ bad c, p

/-- U 的 Zariski 闭子集。 -/
def Closed (Z : Set (Fin 2 → K)) : Prop :=
  ∃ ps : Set Poly, Z = {x | U x ∧ ∀ p ∈ ps, MvPolynomial.eval x p = 0}

/-- 给定集合与 U 的交集上的不等式。对 K 中的数域 E，
要求各坐标都属于 E。 -/
def Estimate (c : ℝ) (S : Set (Fin 2 → K)) : Prop :=
  ∀ u : ℝ, 0 < u → ∃ C : ℝ, ∀ (E : Num) [NumberField E] (x : Fin 2 → K),
    U x → x ∈ S → (∀ i, coords x i ∈ E) →
      hgt (coords x) ≤ c * rad E (coords x) + C * cost u E

/-- 即使只考虑曲线与任一同它相交的基本开集的交集，
在一个固定数域上，高度超出给定倍数的对数根基的部分也已无界。 -/
def Forced (c : ℝ) (s : Curve) : Prop :=
  ∃ (E : Num) (_hE : NumberField E),
    ∀ (M : ℝ) (p : Poly), (locus s.poly \ locus p).Nonempty →
      ∃ x ∈ locus s.poly \ locus p, (∀ i, coords x i ∈ E) ∧
        c * rad E (coords x) + M < hgt (coords x)

/-- 参数取 c 时关于闭例外集的结论。 -/
structure Smallest (c : ℝ) : Prop where
  /-- 这样的曲线只有有限多条。 -/
  finite : (bad c).Finite
  /-- 这些曲线的方程之积非零，其零点集恰为这些曲线的并集。 -/
  nonzero : equation c ≠ 0
  union_eq : exceptional c = locus (equation c)
  /-- 定义在 ℚ 上。 -/
  rational : ∃ q : MvPolynomial (Fin 2) ℚ,
    MvPolynomial.map (algebraMap ℚ K) q = equation c
  closed : Closed (exceptional c)
  proper : ∃ x, U x ∧ x ∉ exceptional c
  /-- 该集合的每个非空基本开子集都是无限集。 -/
  no_isolated : ∀ p : Poly, (exceptional c \ locus p).Nonempty →
    (exceptional c \ locus p).Infinite
  /-- 不等式在该集合之外成立。 -/
  upper : Estimate c (exceptional c)ᶜ
  /-- 该集合是所有闭例外集中的最小者。 -/
  minimal : ∀ Z, Closed Z → Estimate c Zᶜ → exceptional c ⊆ Z
  /-- 逐条曲线的相应结论。 -/
  good : ∀ s : Curve, ¬ Box c s → Estimate c (locus s.poly)
  forced : ∀ s : Curve, Box c s → Forced c s

/-! ### 例外曲线方程的可计算性 -/

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective MvPolynomial

/-- 同一个可计算函数返回代数数域上互不相同的曲线方程，
以及它们在有理数域上的乘积。对每个复系数的实部和虚部，
该函数都使用有效的隔离区间。 -/
def CanCompute {K : Type} [Field K] [Algebra ℚ K] (toQbar : K ≃ₐ[ℚ] qbar)
    (bad : ℝ → Set (MvPolynomial (Fin 2) K)) : Prop :=
  ∃ f : RatCode → PolyCode RatCode × List (PolyCode ComplexCode),
    Computable f ∧
    ∀ c, 1 < decodeRat c →
      let q := decodePoly decodeRat 2 (f c).1
      let ps := (f c).2.map (decodePoly (toQbar.symm ∘ decodeComplex) 2)
      map (algebraMap ℚ K) q = ps.prod ∧
      (∀ p, p ∈ ps ↔ p ∈ bad (decodeRat c)) ∧ ps.Nodup ∧
      (∀ t ∈ (f c).1, ∀ i ∈ t.1, i < 2) ∧
      (∀ l ∈ (f c).2, ∀ t ∈ l,
        ((∀ y, t.2.1.describes y ↔ y = (decodeAlg t.2.1 : ℝ)) ∧
         (∀ y, t.2.2.describes y ↔ y = (decodeAlg t.2.2 : ℝ))) ∧
        ∀ i ∈ t.1, i < 2)

end OAI.NumberTheory.Vojta.Unbounded.Four

namespace OAI.NumberTheory.Vojta.Unbounded

open Four

/-- 当 c 为有理数时，可以计算最小例外集。
这里的可计算性是指可计算各例外曲线及其并集的方程。 -/
theorem minimal_four_term_exception :
  (∀ c : ℝ, 1 < c → Smallest c) ∧ CanCompute toQbar bad := by
  sorry

end OAI.NumberTheory.Vojta.Unbounded
