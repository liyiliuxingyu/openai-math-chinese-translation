module
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
public import Mathlib

@[expose] public noncomputable section

set_option autoImplicit false

-- 与定义表示时使用的代数实例保持一致。
attribute [-instance] CommCStarAlgebra.toNormedCommRing IsDomain.of_isSimpleRing
attribute [local instance 2000] Module.Free.of_divisionRing Subspace.instModuleDualFiniteDimensional

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian

variable {K : Type} [Field K]

abbrev Galois (K : Type) [Field K] := Gal(AlgebraicClosure K/K)

open NumberField

abbrev FinitePrime (K : Type) [Field K] [NumberField K] :=
  IsDedekindDomain.HeightOneSpectrum (𝓞 K)

variable [NumberField K]

def q (v : FinitePrime K) : ℕ := v.asIdeal.absNorm

/-- 用归一化绝对值给出代数闭包中位于 v 之上的一个素位。 -/
structure Prolong (v : FinitePrime K) where
  abs : AbsoluteValue (AlgebraicClosure K) ℝ
  nonarch : IsNonarchimedean abs
  above (x : K) : abs (algebraMap _ _ x) ≤ 1 ↔ (v.valuation K) x ≤ 1
  normalization : ∀ p : Nat.Primes, p.val ∣ q v → abs p.val = (p.val : ℝ)⁻¹

namespace Prolong
variable {v : FinitePrime K} (w : Prolong v)

def Decomposition (σ : Galois K) : Prop := ∀ x, w.abs (σ x) = w.abs x

def Inertia (σ : Galois K) : Prop :=
  w.Decomposition σ ∧ ∀ x, w.abs x ≤ 1 → w.abs (σ x - x) < 1

/-- 算术 Frobenius 的一个提升。 -/
def Arithmetic (σ : Galois K) : Prop :=
  w.Decomposition σ ∧ ∀ x, w.abs x ≤ 1 → w.abs (σ x - x ^ q v) < 1

end Prolong

scoped instance instFactPrimeValNat_oAI (ℓ : Nat.Primes) : Fact ℓ.val.Prime := ⟨ℓ.prop⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace

/-- 有限维复表示。 -/
structure Rho (G : Type) [Group G] where
  carrier : Type
  [addCommGroup : AddCommGroup carrier]
  [mod : Module ℂ carrier]
  [finite : FiniteDimensional ℂ carrier]
  ρ : Representation ℂ G carrier

namespace Rho

variable {G : Type} [Group G]

attribute [instance] addCommGroup mod finite

instance : CoeSort (Rho G) Type := ⟨carrier⟩

abbrev of {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (ρ : Representation ℂ G E) : Rho G where
  carrier := E
  ρ := ρ

variable (V W : Rho G)

def char : G → ℂ := V.ρ.character

/-- 计入代数重数的谱。 -/
def roots (g : G) : Multiset ℂ := (V.ρ g).charpoly.roots

abbrev prod : Rho G := of (V.ρ.prod W.ρ)

abbrev dual : Rho G := of V.ρ.dual

abbrev twist (χ : G →* ℂ) : Rho G := of (E := V) {
  toFun g := χ g • V.ρ g
  map_one' := by simp
  map_mul' _ _ := by rw [map_mul, map_mul, smul_mul_smul_comm]
}

abbrev Irred : Prop := V.ρ.IsIrreducible

abbrev Semisimple : Prop := V.ρ.IsSemisimpleRepresentation

end Rho

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace

open Abelian

/-- 为 `K` 的每个有限素位给出标号（`index` 为双射），并选定该素位的延拓和
算术 Frobenius 的提升。
`q` 是剩余域的基数，`p` 是该素位下方的有理素数，
`inertia` 是所选延拓处的惯性群。 -/
structure FrobeniusData (K : Type) [Field K] [NumberField K] where
  V : Type
  index : V ≃ FinitePrime K
  q : V → ℕ
  p : V → Nat.Primes
  prolong (v : V) : Prolong (index v)
  frob : V → Galois K
  inertia : V → Subgroup (Galois K)
  q_eq (v : V) : q v = Abelian.q (index v)
  p_dvd (v : V) : (p v).val ∣ q v
  arithmetic (v : V) : (prolong v).Arithmetic (frob v)
  mem_inertia (v : V) (σ) : σ ∈ inertia v ↔ (prolong v).Inertia σ

/-- 将标量扩张到 ℂ 所得的 ℓ 进分圆特征。 -/
def cyclo (K : Type) [Field K] (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] :
    Galois K →* ℂ :=
  let χ := (cyclotomicCharacter (AlgebraicClosure K) ℓ.val).comp
    (MulSemiringAction.toRingAut (Galois K) (AlgebraicClosure K))
  let i := (algebraMap ℚ_[ℓ] ℂ).comp (algebraMap ℤ_[ℓ] ℚ_[ℓ])
  i.toMonoidHom.comp ((Units.coeHom ℤ_[ℓ]).comp χ)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace

open scoped BSDSpec.Abelian

/-- ℓ 进连续性。在 ℚ_ℓ 上使用由所有代数线性泛函
诱导的弱拓扑。当定义域紧时，这等价于该函数取值于
某个有限维 ℚ_ℓ 子空间且作为到该子空间的函数连续。
若像不包含在任何这样的子空间内，就可找到一个线性泛函
在该像上无界。在有限维子空间上，这一条件就是
各坐标连续。这里没有使用 ℂ 的拓扑。 -/
def Weak (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] {X : Type*} [TopologicalSpace X]
    (c : X → ℂ) : Prop :=
  ∀ f : ℂ →ₗ[ℚ_[ℓ]] ℚ_[ℓ], Continuous (fun x => f (c x))

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace

open Abelian Filter

structure PureAt (E : IntermediateField ℚ ℂ) (q : ℕ) (w : ℕ) (Λ : Multiset ℂ) : Prop where
  moment (n : ℕ) : (Λ.map (· ^ n)).sum ∈ E
  integral : ∀ x ∈ Λ, IsIntegral ℤ x
  norm : ∀ x ∈ Λ, ∀ σ : ℂ →+* ℂ, ‖σ x‖ = (q : ℝ) ^ ((w : ℝ) / 2)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- 由 `x` 及其逐点逆的各个矩阵元生成的代数。将它声明为
`irreducible` 以控制 `f ∈ regAlong x` 这类表达式的精化开销，
用 `unfold regAlong` 展开。 -/
@[irreducible]
def regAlong {S : Type} (x : S → GL n ℂ) : Subalgebra ℂ (S → ℂ) :=
  Algebra.adjoin ℂ (
    (Set.range fun ij : n × n => fun s => (x s).val ij.1 ij.2) ∪
    (Set.range fun ij : n × n => fun s => (x s)⁻¹.val ij.1 ij.2))

/-- `GL` 上的正则函数。 -/
abbrev regGL (n : Type) [Fintype n] [DecidableEq n] : Subalgebra ℂ (GL n ℂ → ℂ) :=
  regAlong id

/-- 正则函数的限制。 -/
abbrev reg (M : Subgroup (GL n ℂ)) : Subalgebra ℂ (M → ℂ) :=
  regAlong M.subtype

/-- 预复合保持函数的正则性。 -/
def RegularMap {M : Subgroup (GL m ℂ)} {N : Subgroup (GL n ℂ)} (φ : M → N) : Prop :=
  ∀ f ∈ reg N, (fun g => f (φ g)) ∈ reg M

/-- 在 `GL` 中的 Zariski 闭包。 -/
def zclosure (S : Set (GL n ℂ)) : Set (GL n ℂ) :=
  {g | ∀ f ∈ regGL n, (∀ x ∈ S, f x = 0) → f g = 0}

def ZClosed (S : Set (GL n ℂ)) : Prop := zclosure S ⊆ S

/-- 作为子群的 Zariski 闭包（此处取生成子群不会改变集合）。 -/
def zcl (M : Subgroup (GL n ℂ)) : Subgroup (GL n ℂ) :=
  Subgroup.closure (zclosure M)

attribute [local instance 2000] FiniteDimensional.finiteDimensional_self in
/-- 用坐标写出的表示（采用列向量约定）。 -/
abbrev Rho.ofGL {G : Type} [Group G] (V : G →* GL n ℂ) : Rho G :=
  of ((Matrix.toLinAlgEquiv' (n := n) (R := ℂ)).toMonoidHom.comp
    ((Units.coeHom _).comp V))

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace

variable {n : Type} [Fintype n] [DecidableEq n]

/-- `M` 的所有包含 1 的相对 Zariski 开闭子集之交。
`x ∈ M` 的判据如下。每当把 `M` 划分为两个 Zariski 闭集
`A` 和 `B` 并且 `1 ∈ A` 时，都有 `x ∈ A`。 -/
def componentSet (M : Subgroup (GL n ℂ)) : Set (GL n ℂ) :=
  {x | x ∈ M ∧
    ∀ A B, ZClosed A → ZClosed B →
      (M : Set (GL n ℂ)) ⊆ A ∪ B → (∀ y ∈ M, y ∈ A → y ∈ B → False) →
      1 ∈ A → x ∈ A}

/-- 作为 `GL` 子群的单位连通分支（取生成子群不会改变集合）。 -/
def component (M : Subgroup (GL n ℂ)) : Subgroup (GL n ℂ) :=
  Subgroup.closure (componentSet M)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace

open Abelian Filter

namespace Monodromy

/-- 换位子群逐点固定的子表示（即像为阿贝尔群的最大
子表示）。 -/
def ab {G : Type} [Group G] (V : Rho G) : Rho G :=
  Rho.of (V.ρ.toInvariants (commutator G))

variable {K : Type} [Field K] [NumberField K]

/-- 特征值的幂和属于 E（即以这些特征值为根的首一多项式定义在 E 上）。 -/
def Rational (E : IntermediateField ℚ ℂ) (Λ : Multiset ℂ) : Prop :=
  ∀ n : ℕ, (Λ.map (· ^ n)).sum ∈ E

/-- 单值群（只取单位连通分支）。 -/
def group {n : Type} [Fintype n] [DecidableEq n]
    (ρ : Galois K →* GL n ℂ) : Subgroup (GL n ℂ) :=
  component (zcl ρ.range)

/-- 关于连通单值群的结论。
存在正则同构，若表示不可约，则二者作为子群共轭。 -/
def GroupMatch {n : Type} [Fintype n] [DecidableEq n] (M N : Subgroup (GL n ℂ)) : Prop :=
  ((Rho.ofGL M.subtype).Irred ↔ (Rho.ofGL N.subtype).Irred) ∧
  ∃ e : M ≃* N, RegularMap e ∧ RegularMap e.symm ∧
    ((Rho.ofGL M.subtype).Irred → ∃ P : GL n ℂ, ∀ x : M, (e x : GL n ℂ) = P * (x : GL n ℂ) * P⁻¹)

end Monodromy

namespace FrobeniusData

open Monodromy

variable {K : Type} [Field K] [NumberField K]

def AgreeRoots (F : FrobeniusData K) (V W : Rho (Galois K)) : Prop :=
  ∀ᶠ v in cofinite, V.roots (F.frob v) = W.roots (F.frob v)

/-- 允许的权。从 Frobenius 谱纯且整的表示出发，
再允许取直和、对偶、Tate 扭曲和子商。 -/
inductive Weighted (F : FrobeniusData K) (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] : Rho (Galois K) → Prop
  | pure (V : Rho (Galois K)) (w : ℕ)
      (h : ∀ᶠ v in cofinite, PureAt ⊤ (F.q v) w (V.roots (F.frob v))) :
      Weighted F ℓ V
  | prod {V W} : Weighted F ℓ V → Weighted F ℓ W → Weighted F ℓ (V.prod W)
  | dual {V} : Weighted F ℓ V → Weighted F ℓ V.dual
  | twist {V} (i : ℤ) :
      Weighted F ℓ V → Weighted F ℓ (V.twist ((zpowGroupHom i).comp (cyclo K ℓ)))
  | sub {V W : Rho (Galois K)} (f : V.ρ.IntertwiningMap W.ρ) :
      Function.Injective f → Weighted F ℓ W → Weighted F ℓ V
  | quot {V W : Rho (Galois K)} (f : W.ρ.IntertwiningMap V.ρ) :
      Function.Surjective f → Weighted F ℓ W → Weighted F ℓ V

attribute [local instance 2000] CommCStarAlgebra.toNormedCommRing in
/-- 除有限多个素位外具有 E 有理性的一种实现。 -/
structure Realization (F : FrobeniusData K) (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ]
    (E : IntermediateField ℚ ℂ) (V : Rho (Galois K)) : Prop where
  semisimple : V.Semisimple
  weak : Weak ℓ V.char
  unram : ∀ᶠ v in cofinite, F.inertia v ≤ V.ρ.ker
  weighted : Weighted F ℓ V
  finite : FiniteDimensional ℚ E
  rational : ∀ᶠ v in cofinite, Rational E (V.roots (F.frob v))

/-- 相容性结论（应用于阿贝尔部分）。 -/
def Match (F : FrobeniusData K) (ℓ ℓ' : Nat.Primes) (E : IntermediateField ℚ ℂ)
    (X Y : Rho (Galois K)) : Prop :=
  ∀ v, F.p v ≠ ℓ → F.p v ≠ ℓ' →
    (F.inertia v ≤ X.ρ.ker ↔ F.inertia v ≤ Y.ρ.ker) ∧
    (F.inertia v ≤ X.ρ.ker →
      X.roots (F.frob v) = Y.roots (F.frob v) ∧ Rational E (X.roots (F.frob v)))

end FrobeniusData

namespace Monodromy

/-- 对于相容的半单实现，阿贝尔部分相容，
且连通代数单值群同构。当定义这些群的表示不可约时，
这些群共轭。 -/
theorem monodromy_independence (K : Type) [Field K] [NumberField K] :
    ∃ F : FrobeniusData K,
    ∀ (ℓ ℓ' : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] [Algebra ℚ_[ℓ'] ℂ] (E : IntermediateField ℚ ℂ),
      -- 阿贝尔部分
      (∀ V W : Rho (Galois K),
        F.Realization ℓ E V → F.Realization ℓ' E W → F.AgreeRoots V W →
          F.Match ℓ ℓ' E (ab V) (ab W)) ∧
      -- 连通单值群
      (∀ (n : Type) [Fintype n] [DecidableEq n] (ρ ρ' : Galois K →* GL n ℂ),
        F.Realization ℓ E (Rho.ofGL ρ) → F.Realization ℓ' E (Rho.ofGL ρ') →
        F.AgreeRoots (Rho.ofGL ρ) (Rho.ofGL ρ') →
          GroupMatch (group ρ) (group ρ')) := by
  sorry

end Monodromy

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace

end
