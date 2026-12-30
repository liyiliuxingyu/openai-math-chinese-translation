import OAI.NumberTheory.ArithmeticGroups.Data
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 参照数据 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Datum

noncomputable section

/-! 参照数据是一个实际的 Hermitian 格，配有整极化及
CongruenceLevel 中的周期族。其中不含模概形、商的等同，
也不含任何关于算术紧性或比较的断言。 -/

open scoped Classical

open OAI.NumberTheory.ArithmeticGroups.Data.CongruenceLevel

variable (E : Type*) [Field E] [NumberField E] [Algebra ℚ E]
  [NumberField.IsCMField E]

/-- 秩三 PEL 问题选用的带标记格输入数据。初等因子类型
通过 `IsAdmissible` 与整形式相联系，因而受到约束，
不能任意选作模空间的标号。 -/
structure RankThreePELDatum (s : ℕ) where
  embeddings : Fin s → E →ₐ[ℚ] ℂ
  distinguished : Fin s
  compactSigns : Fin s → Bool
  b : E
  imaginaryScalar : E
  denominator : ℕ
  lattice : Submodule ℤ (NumberTheory.ArithmeticGroups.Data.CongruenceLevel.VE E)
  integralForm : lattice →ₗ[ℤ] lattice →ₗ[ℤ] ℤ
  polarizationType : Fin (3 * s) → ℕ
  periodFamily : Geometry.ComplexBall.PrescribedSignsB.BallChart → Submodule ℂ (Geometry.ComplexBall.PrescribedSignsB.Ambient (Fin s))

namespace RankThreePELDatum

variable {E} {s : ℕ} (P : RankThreePELDatum E s)

def μ : E →+* ℂ := (P.embeddings P.distinguished).toRingHom

def traceForm (x y : NumberTheory.ArithmeticGroups.Data.CongruenceLevel.VE E) : ℚ :=
  (P.denominator : ℚ) * Algebra.trace ℚ E
    (P.imaginaryScalar * NumberTheory.ArithmeticGroups.Data.CongruenceLevel.hermitian P.b x y)

def domain : Set Geometry.ComplexBall.PrescribedSignsB.BallChart :=
  {z | (Geometry.ComplexBall.PrescribedSignsB.localB P.embeddings (Matrix.diagonal ![1, 1, P.b])
    P.distinguished (Geometry.ComplexBall.PrescribedSignsB.lineVector z) (star (Geometry.ComplexBall.PrescribedSignsB.lineVector z))).re < 0}

def firstLieRank (i : Fin s) : ℕ :=
  if i = P.distinguished then 2 else if P.compactSigns i then 3 else 0

/-- 以原稿中的 Galois 自同构为指标的李代数秩。固定的复嵌入
给出每个自同构与一条嵌入直线之间的对应。 -/
def lieRank (τ : E ≃ₐ[ℚ] E) : ℕ :=
  ∑ i : Fin s,
    if P.μ.comp τ.toRingHom = (P.embeddings i).toRingHom then P.firstLieRank i
    else if P.μ.comp τ.toRingHom = (ComplexMultiplication.EmbeddingHodgeType.CM.conjugateEmbedding (P.embeddings i)).toRingHom
      then 3 - P.firstLieRank i else 0

/-- 格极化的有限余核具有指定的初等因子，
这里采用与 HilbertConstruction 相同的成对重复约定。 -/
def HasPolarizationType : Prop :=
  Nonempty (((P.lattice →ₗ[ℤ] ℤ) ⧸ P.integralForm.range) ≃+
    ((∀ i : Fin (3 * s), ZMod (P.polarizationType i)) ×
      (∀ i : Fin (3 * s), ZMod (P.polarizationType i))))

/-- 参照数据上的自然假设。周期这一条恰为 CongruenceLevel 中的
解析纤维模型，并未断言族与概形之间存在比较。 -/
def IsAdmissible : Prop :=
  Function.Bijective
    (fun p : Fin s × Bool => if p.2 then ComplexMultiplication.EmbeddingHodgeType.CM.conjugateEmbedding (P.embeddings p.1)
      else P.embeddings p.1) ∧
  NumberField.IsCMField.complexConj E P.b = P.b ∧
  P.b ≠ 0 ∧
  (P.μ P.b).re < 0 ∧
  (∀ i, i ≠ P.distinguished → 0 < (P.embeddings i P.b).re) ∧
  (∀ x : NumberTheory.ArithmeticGroups.Data.CongruenceLevel.VE E, NumberTheory.ArithmeticGroups.Data.CongruenceLevel.hermitian P.b x x = 0 → x = 0) ∧
  P.imaginaryScalar ≠ 0 ∧
  NumberField.IsCMField.complexConj E P.imaginaryScalar = -P.imaginaryScalar ∧
  0 < P.denominator ∧
  NumberTheory.ArithmeticGroups.Data.CongruenceLevel.FullStableLattice P.lattice ∧
  (∀ x y : P.lattice, (P.integralForm x y : ℚ) = P.traceForm x y) ∧
  (∀ x : P.lattice, P.integralForm x x = 0) ∧
  (∀ x : P.lattice, (∀ y, P.integralForm x y = 0) → x = 0) ∧
  (∀ i, 0 < P.polarizationType i) ∧
  (∀ i j, i ≤ j → P.polarizationType i ∣ P.polarizationType j) ∧
  P.HasPolarizationType ∧
  Geometry.ComplexBall.PrescribedSignsB.HolomorphicFamily P.domain (3 * s) P.periodFamily ∧
  (∀ z ∈ P.domain,
    (∀ u, u ∈ P.periodFamily z ↔
      Geometry.ComplexBall.PrescribedSignsB.Prescribed (Geometry.ComplexBall.PrescribedSignsB.localB P.embeddings (Matrix.diagonal ![1, 1, P.b]))
        P.distinguished P.compactSigns z u) ∧
    NumberTheory.ArithmeticGroups.Data.CongruenceLevel.AnalyticPolarizedFiber P.embeddings P.lattice P.traceForm (P.periodFamily z))

end RankThreePELDatum

end

end OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Datum
