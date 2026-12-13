import Mathlib
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

noncomputable section
universe u v w
open Filter
open scoped TensorProduct Topology
namespace NuclearUltrapower

/- 二进有理系数环恰为 Z[1/2]。 -/
abbrev Dyadic := Localization.Away (2 : ℤ)
abbrev Vector3 := Fin 3 → Dyadic
abbrev SL3Z := Matrix.SpecialLinearGroup (Fin 3) ℤ

noncomputable def dyadicTwo : Dyadicˣ :=
  (IsLocalization.Away.isUnit_of_dvd (S := Dyadic) (2 : ℤ) (dvd_refl _)).unit

noncomputable def matrixAction (M : SL3Z) : Vector3 ≃ₗ[Dyadic] Vector3 :=
  Matrix.SpecialLinearGroup.toLin'
    (Matrix.SpecialLinearGroup.map (Int.castRingHom Dyadic) M)

noncomputable def dilationAction (g : SL3Z × Multiplicative ℤ) :
    Vector3 ≃ₗ[Dyadic] Vector3 :=
  (matrixAction g.1).trans (LinearEquiv.smulOfUnit (dyadicTwo ^ g.2.toAdd))

noncomputable def groupAction :
    (SL3Z × Multiplicative ℤ) →* MulAut (Multiplicative Vector3) where
  toFun g := AddEquiv.toMultiplicative (dilationAction g).toAddEquiv
  map_one' := by
    ext v i
    simp [dilationAction, matrixAction, LinearEquiv.smulOfUnit]
  map_mul' g h := by
    ext v i
    simp [dilationAction, matrixAction, LinearEquiv.smulOfUnit, zpow_add,
      map_mul, mul_smul, Units.smul_def, mul_left_comm]

/-- 半直积构造中所用的具体群。 -/
abbrev G := SemidirectProduct (Multiplicative Vector3)
  (SL3Z × Multiplicative ℤ) groupAction

section UltrapowerDefinition
variable (B : Type u) [CStarAlgebra B] (ω : Ultrafilter ℕ)

/-- 赋予上确界范数的有界序列。N 取离散拓扑。 -/
abbrev BoundedSeq := BoundedContinuousFunction ℕ B

/-- 模 I_omega(B) 相等，等价于差的范数沿超滤子趋于零。 -/
def ultraRel (x y : BoundedSeq B) : Prop :=
  Tendsto (fun n => x n - y n) (ω : Filter ℕ) (𝓝 0)

/-- 定义范数超幂（区别于代数超幂）的环同余关系。 -/
def ultraCon : RingCon (BoundedSeq B) where
  r := ultraRel B ω
  iseqv := {
    refl := fun x => by simp [ultraRel]
    symm := fun {x y} h => by
      simpa only [ultraRel, neg_sub, neg_zero] using h.neg
    trans := fun {x y z} hxy hyz => by
      simpa only [ultraRel, sub_add_sub_cancel, zero_add] using hxy.add hyz }
  add' := by
    intro x y z t hxy hzt
    simpa only [ultraRel, BoundedContinuousFunction.add_apply, ← add_sub_add_comm, zero_add]
      using hxy.add hzt
  mul' := by
    intro x y z t hxy hzt
    have h₁ := hxy.zero_mul_isBoundedUnder_le (Filter.isBoundedUnder_of ⟨‖z‖, fun index => z.norm_coe_le_norm index⟩)
    have h₂ := Filter.isBoundedUnder_le_mul_tendsto_zero (Filter.isBoundedUnder_of ⟨‖y‖, fun index => y.norm_coe_le_norm index⟩) hzt
    simpa only [ultraRel, BoundedContinuousFunction.mul_apply, sub_mul, mul_sub,
      sub_add_sub_cancel, zero_add] using h₁.add h₂

/-- 作为复星代数的商恰为 l-infinity(N,B)/I_omega(B)。
取商将差沿超滤子趋于零的序列等同起来。 -/
abbrev NormUltrapower := (ultraCon B ω).Quotient

instance : Star (NormUltrapower B ω) where
  star := Quotient.map' star (fun first second hypothesis => by
    change ultraRel B ω (star first) (star second)
    simpa only [ultraRel, star_sub, star_zero, BoundedContinuousFunction.star_apply] using hypothesis.star)

instance : StarRing (NormUltrapower B ω) where
  star_involutive := by
    intro x
    induction x using Quotient.inductionOn with | h x =>
      exact congrArg Quotient.mk'' (star_star x)
  star_mul := by
    intro x y
    induction x using Quotient.inductionOn with | h x =>
      induction y using Quotient.inductionOn with | h y =>
        exact congrArg Quotient.mk'' (star_mul x y)
  star_add := by
    intro x y
    induction x using Quotient.inductionOn with | h x =>
      induction y using Quotient.inductionOn with | h y =>
        exact congrArg Quotient.mk'' (star_add x y)

instance : StarModule ℂ (NormUltrapower B ω) where
  star_smul := by
    intro c x
    induction x using Quotient.inductionOn with | h x =>
      exact congrArg Quotient.mk'' (star_smul c x)

/-- 自由性要求 N 的任何有限子集都不属于这个超滤子。 -/
def IsFree (ω : Ultrafilter ℕ) : Prop :=
  ∀ F : Finset ℕ, (F : Set ℕ) ∉ (ω : Filter ℕ)

end UltrapowerDefinition

/-- 封装了相关结构的复 Hilbert 空间，不作任何可分性假设。 -/
structure ComplexHilbert where
  carrier : Type u
  [normed : NormedAddCommGroup carrier]
  [inner : InnerProductSpace ℂ carrier]
  [complete : CompleteSpace carrier]

attribute [instance] ComplexHilbert.normed ComplexHilbert.inner ComplexHilbert.complete
instance : CoeSort ComplexHilbert (Type u) := ⟨ComplexHilbert.carrier⟩

section TensorNormDefinitions
variable {B : Type u} {C : Type v} [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]

/-- 在两个独立的 Hilbert 空间上对代数张量积作空间求值。
取 Hilbert 空间完备化后，其算子范数不变。 -/
def spatialEval (H K : ComplexHilbert.{w})
    (ρ : B →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (σ : C →⋆ₙₐ[ℂ] (K →L[ℂ] K)) :
    B ⊗[ℂ] C →ₗ[ℂ] ((H ⊗[ℂ] K) →L[ℂ] (H ⊗[ℂ] K)) :=
  TensorProduct.lift (LinearMap.mk₂ ℂ (fun b c => TensorProduct.mapL (ρ b) (σ c))
    (by intros; simp [TensorProduct.mapL_add_left])
    (by intros; simp [TensorProduct.mapL_smul_left])
    (by intros; simp [TensorProduct.mapL_add_right])
    (by intros; simp [TensorProduct.mapL_smul_right]))

/-- 在同一 Hilbert 空间上求值，只在两个值域彼此交换时使用。 -/
def commutingEval (H : ComplexHilbert.{w})
    (ρ : B →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (σ : C →⋆ₙₐ[ℂ] (H →L[ℂ] H)) :
    B ⊗[ℂ] C →ₗ[ℂ] (H →L[ℂ] H) :=
  (LinearMap.mul' ℂ (H →L[ℂ] H)).comp
    (TensorProduct.map
      (show B →ₗ[ℂ] (H →L[ℂ] H) from
        { toFun := ρ, map_add' := map_add ρ, map_smul' := map_smul ρ })
      (show C →ₗ[ℂ] (H →L[ℂ] H) from
        { toFun := σ, map_add' := map_add σ, map_smul' := map_smul σ }))

/-- 极小 C*-张量范数，即遍历空间表示所取的上确界。 -/
def minTensorNorm (x : B ⊗[ℂ] C) : ℝ :=
  sSup {r | ∃ (H K : ComplexHilbert.{w})
    (ρ : B →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (σ : C →⋆ₙₐ[ℂ] (K →L[ℂ] K)),
    r = ‖spatialEval H K ρ σ x‖}

/-- 极大 C*-张量范数，即遍历相互交换的表示所取的上确界。 -/
def maxTensorNorm (x : B ⊗[ℂ] C) : ℝ :=
  sSup {r | ∃ (H : ComplexHilbert.{w})
    (ρ : B →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (σ : C →⋆ₙₐ[ℂ] (H →L[ℂ] H)),
    (∀ b c, Commute (ρ b) (σ c)) ∧ r = ‖commutingEval H ρ σ x‖}

/-- 采用张量范数表述中的约定来定义核性。
第二个 C*-代数无须含幺、非零或可分。 -/
def IsNuclear (B : Type u) [NonUnitalCStarAlgebra B] : Prop :=
  ∀ (C : Type v) [NonUnitalCStarAlgebra C] (x : B ⊗[ℂ] C),
    minTensorNorm.{u, v, max u v} x = maxTensorNorm.{u, v, max u v} x
end TensorNormDefinitions

/-- 非零含幺复 C*-代数。 -/
structure UnitalCStar where
  carrier : Type u
  [cstar : CStarAlgebra carrier]
  [nontrivial : Nontrivial carrier]
attribute [instance] UnitalCStar.cstar UnitalCStar.nontrivial
instance : CoeSort UnitalCStar (Type u) := ⟨UnitalCStar.carrier⟩

/-- 用于定义全群 C*-代数的泛性质，此处取全群代数而非约化群代数。
稠密生成条件明确指定了所要取的完备化。
这属于定义中的数据，主命题不暗中将其作为假设。 -/
def IsFullGroupAlgebra (A : UnitalCStar.{u}) (ι : G →* unitary A) : Prop :=
  Dense (Submodule.span ℂ (Set.range (fun g => (ι g : A))) : Set A) ∧
  ∀ (D : UnitalCStar.{u}) (ρ : G →* unitary D),
    ∃! φ : A →⋆ₐ[ℂ] D, ∀ g, φ (ι g) = (ρ g : D)

/-- 两条 Cuntz 关系，并明确要求保持单位元。 -/
def CuntzTwoRelations {D : Type u} [CStarAlgebra D] (s : Fin 2 → D) : Prop :=
  (∀ i, star (s i) * s i = 1) ∧ ∑ i, s i * star (s i) = 1

/-- 由两个 Cuntz 等距算子生成的泛非零含幺 C*-代数。 -/
def IsCuntzTwoAlgebra (O : UnitalCStar.{u}) (s : Fin 2 → O) : Prop :=
  CuntzTwoRelations s ∧
  ∀ (D : UnitalCStar.{u}) (r : Fin 2 → D), CuntzTwoRelations r →
    ∃! φ : O →⋆ₐ[ℂ] D, ∀ i, φ (s i) = r i

/-- 论文的主命题及其中明确陈述的 O_2 推论。
证明它必须构造出这两个泛 C*-代数。 -/
def MainStatementWithCuntzCorollary : Prop :=
  ∃ (A : UnitalCStar.{u}) (ι : G →* unitary A),
    IsFullGroupAlgebra A ι ∧ TopologicalSpace.SeparableSpace A ∧
    (∀ (B : UnitalCStar.{u}), IsNuclear.{u, u} B →
      ∀ (ω : Ultrafilter ℕ), IsFree ω →
        ¬ ∃ φ : A →⋆ₐ[ℂ] NormUltrapower B ω, Function.Injective φ) ∧
    ∃ (O : UnitalCStar.{u}) (s : Fin 2 → O), IsCuntzTwoAlgebra O s ∧
      ∀ (ω : Ultrafilter ℕ), IsFree ω →
        ¬ ∃ φ : A →⋆ₐ[ℂ] NormUltrapower O ω, Function.Injective φ

end NuclearUltrapower
end

namespace NuclearUltrapower

/-- 该二进群的全群 C*-代数不能嵌入核代数的范数超幂，
其中包括关于由两个等距算子生成的泛 Cuntz 代数的推论。 -/
theorem main_no_embedding : MainStatementWithCuntzCorollary.{0} := by
  sorry

end NuclearUltrapower

end OAI
