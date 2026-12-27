module
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
public import Mathlib

@[expose] public noncomputable section

set_option autoImplicit false

-- 使用平展景的范畴实例。
attribute [-instance] CategoryTheory.catToReflQuiver

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec

local instance Fontaine.prime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩

namespace Fontaine

/-- 倾斜体中的元素。 -/
def Compatible (p : Nat.Primes) {C : Type} [NormedField C] (x : ℕ → C) : Prop :=
  ‖x 0‖ ≤ 1 ∧ ∀ n, x (n+1) ^ (p : ℕ) = x n

/-- 借助鬼分量 θφ^(-n) 确定 A_inf。
事实上，借助这些坐标，模 p 约化将 A/p 与倾斜体等同，
核由 `integral` 和 `detect` 确定，像由 `digit` 和 `lift` 确定。
所以由严格性可知 A 是 Witt 环（由 A 包含于 D 知 A 无 p 挠元）。
各分支由在 Teichmüller 代表元上的取值刻画。 -/
structure Source (p : Nat.Primes) where
  C : Type
  [fieldC : NormedField C]
  complete : CompleteSpace C
  emb : PadicAlgCl p →+* C
  isometry : Isometry emb
  dense : DenseRange emb

  A : Type
  [ringA : CommRing A]
  adic : IsAdicComplete (Ideal.span {(p : A)}) A
  leg (n : ℕ) : A →+* C
  integral (a : A) (n : ℕ) : ‖leg n a‖ ≤ 1
  detect (a : A) : (∀ n, ‖leg n a‖ ≤ ‖(p : C)‖) → (p : A) ∣ a
  leg_surj (x : C) : ‖x‖ ≤ 1 → ∃ a, leg 0 a = x
  lift (x : ℕ → C) : Compatible p x → ∃ a : A, ∀ n, leg n a = x n
  digit (a : A) : ∃ b : A, Compatible p (fun n => leg n b) ∧ (p : A) ∣ a - b

attribute [instance] Source.fieldC Source.ringA

/-- D = B_dR 内的 A_cris。取 p 进完备化（除幂严格
稠密），同时确定到 D 的嵌入。为具体起见，我们用
显式的集合公式指定其像。先取除幂环关于滤过的闭包，
再在所得闭包内改取该环的 p 进闭包。 -/
structure IsEnvelope (p : Nat.Primes) {A D : Type} [CommRing A] [Field D]
    (plus : Subring D) (f : A →+* D) (ξ : D) (dp acris : Subring D) : Prop where
  divided : dp = f.range ⊔ Subring.closure (Set.range fun n : ℕ => ξ^n / n.factorial)
  completion : IsAdicComplete (Ideal.span {(p : acris)}) acris
  incl : dp ≤ acris
  density : ∀ x ∈ acris, ∀ n : ℕ, ∃ y ∈ dp, (x - y) / p^n ∈ acris
  strict : ∀ x ∈ acris, (p : D) * x ∈ dp → x ∈ dp
  formula (x : D) : x ∈ acris ↔
    ∀ m : ℕ, ∃ y ∈ dp, ∀ n : ℕ, ∃ z ∈ dp, ((x - y) / p^m - z) / ξ^n ∈ plus

end Fontaine

open Fontaine in
/-- 用分圆坐标描述 Fontaine 环（ζ(n) 为一组相容的
本原 p^n 次单位根）。这是一个*判据*，给出的数据和规律足以确定这些环。 -/
structure Fontaine (p : Nat.Primes) (ζ : ℕ → PadicAlgCl p) extends Source p where
  /-- 环 B_dR。 -/
  D : Type
  [fieldD : Field D]
  plus : Subring D
  ι : PadicAlgCl p →+* D
  ι_plus (x) : ι x ∈ plus

  f : A →+* D
  injective : Function.Injective f
  ι_int (x : ℚ_[p]) : ‖x‖ ≤ 1 → ι (algebraMap _ _ x) ∈ f.range
  f_plus (a) : f a ∈ plus

  /-- 元素 [ε^(1/p)]。 -/
  u : A
  leg_u (n : ℕ) : leg n u = emb (ζ (n+1))
  ξ : A
  ξ_eq : ξ = ∑ i ∈ Finset.range p, u^i
  ξ_ne : f ξ ≠ 0
  ker_leg (a : A) : leg 0 a = 0 ↔ ξ ∣ a

  /- 因此 D^+ 是 A[1/p] 的 ξ 进完备化。 -/
  θ : plus →+* C
  θ_ι (x) : θ ⟨_, ι_plus x⟩ = emb x
  θ_f (a) : θ ⟨_, f_plus a⟩ = leg 0 a
  ker_θ (x : plus) : θ x = 0 ↔ (⟨_, f_plus ξ⟩ : plus) ∣ x
  plus_adic : IsAdicComplete (Ideal.span {(⟨_, f_plus ξ⟩ : plus)}) plus
  approx : ∀ x ∈ plus, ∀ n : ℕ, ∃ (m : ℕ) (a : A), (x - f a / p^m) / f ξ ^ n ∈ plus
  invert (x : D) : ∃ n : ℕ, f ξ ^ n * x ∈ plus

  t : D
  t_ne : t ≠ 0
  log (n : ℕ) : (t + ∑ i ∈ Finset.range n, (1 - f u ^ (p : ℕ))^(i+1) / (i+1 : D))
      / f ξ ^ (n+1) ∈ plus

  /- Galois 作用（利用稠密性，通过距离检验相容性）。 -/
  gal (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) : D →+* D
  gal_plus (g) : ∀ x ∈ plus, gal g x ∈ plus
  gal_ι (g x) : gal g (ι x) = ι (g x)
  gal_f (g a) : ∃ b, gal g (f a) = f b ∧
    ∀ n x, dist (leg n b) (emb (g x)) = dist (leg n a) (emb x)

  dp : Subring D
  acris : Subring D
  envelope : IsEnvelope p plus f (f ξ) dp acris

  cris : Subring D
  mem_cris (x : D) : x ∈ cris ↔ ∃ n : ℕ, t^n * x ∈ acris

  /-- Frobenius 作用（仅在 B_cris 上有意义）。 -/
  φ : D → D
  φ_cris : ∃ F : cris →+* cris, ∀ x : cris, φ x = F x
  φ_acris : ∀ x ∈ acris, φ x ∈ acris
  φ_f (a) : Compatible p (fun n => leg n a) → φ (f a) = f a ^ (p : ℕ)
  φ_t : t ∈ acris ∧ φ t = p * t

attribute [instance] Fontaine.fieldD

namespace Fontaine

variable {p : Nat.Primes} {ζ : ℕ → PadicAlgCl p}

def scalar (M : Fontaine p ζ) : ℚ_[p] →+* M.D :=
  M.ι.comp (algebraMap _ _)

end Fontaine
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato
open Nat (Primes)
open scoped ComplexConjugate

scoped instance fact_prime (p : Primes) : Fact p.1.Prime := ⟨p.2⟩

abbrev Galois (K : Type) [Field K] := Gal(AlgebraicClosure K/K)
abbrev Γ := Galois ℚ
def Inertia (q : Primes) (g : Galois ℚ_[q]) : Prop :=
  ∀ x, spectralNorm ℚ_[q] _ x ≤ 1 → spectralNorm ℚ_[q] _ (g x - x) < 1

/-- 选定的素位、复共轭和分解群之间的映射。 -/
structure Places where
  ιInf : AlgebraicClosure ℚ →+* ℂ
  c : Γ
  conjugation (x) : ιInf (c x) = conj (ιInf x)
  ι (q : Primes) : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ_[q]
  loc (q : Primes) : Galois ℚ_[q] →ₜ* Γ
  restriction (q g x) : ι q (loc q g x) = g (ι q x)

section Cocycles
variable {G M : Type} [Group G] [TopologicalSpace G] [AddCommGroup M]
  [TopologicalSpace M] (σ : G → M → M)

def IsCrossed (z : G → M) : Prop :=
  Continuous z ∧ ∀ g h, z (g*h) = z g + σ g (z h)

end Cocycles

/-- 用闭链（`good`）模去边界（`bad`）来表示该模。
此处只要求存在这样的表示，因而在陈述长度等性质时无须给出证明项。 -/
structure Presentation (R : Type) [CommRing R] {A : Type} [AddCommGroup A] [Module R A]
    (good bad : A → Prop) where
  Z : Submodule R A
  mem_Z (z) : z ∈ Z ↔ good z
  H : Type
  [add : AddCommGroup H]
  [moduleH : Module R H]
  classOf : Z →ₗ[R] H
  onto : Function.Surjective classOf
  kernel (z) : classOf z = 0 ↔ bad z.val

attribute [instance] Presentation.add Presentation.moduleH

variable {p : Primes}
    {ι : Type} [Fintype ι] [DecidableEq ι]

open scoped Matrix

def Twist {R : Type} [CommRing R] [Algebra ℤ_[p] R]
    (ρ : Γ →* Matrix ι ι ℤ_[p]) (χ : Γ → R) (g : Γ) : Matrix ι ι R :=
  χ g • (ρ g).map (algebraMap ℤ_[p] R)

/-- 上同调模之间的包含关系及相应的长度等式。
C 是配套的 H² 模。 -/
def Contains {R X Y V : Type} [CommRing R] [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] (i : X →ₗ[R] Y) (b : R) (z : V → Y)
    (C : Type) [AddCommGroup C] [Module R C] : Prop :=
  Nonempty (X ≃ₗ[R] R) ∧ Module.length R C ≠ ⊤ ∧
    ∃ w : V → X, (∀ v x, b • i x = z v ↔ x = w v) ∧
      Module.length R (X ⧸ Submodule.span R (Set.range w)) = Module.length R C

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato

open Nat (Primes)

scoped instance layerAlg (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) :
    Algebra ℤ_[ℓ] (ZMod (ℓ ^ n)) :=
  (PadicInt.toZModPow n).toAlgebra

variable (p : Primes)

abbrev Deck (n : ℕ) := (ZMod (p.val ^ n))ˣ
abbrev Layer (n : ℕ) := MonoidAlgebra (ZMod (p.val ^ n)) (Deck p n)
abbrev Labels (n : ℕ) := MonoidAlgebra ℤ_[p] (Deck p n)

def reduce (n : ℕ) : ℤ_[p]ˣ →* Deck p n :=
  Units.map (PadicInt.toZModPow n).toMonoidHom

/-- Ω 是完整的 ℤp⟦ℤpˣ⟧，所用的是**覆叠变换变量**。
由于各个精度下的满射 π 能分离点并且与 step 相容，
由紧性可将 Ω 与射影极限等同。
ψ(a)=a⁻¹[a⁻¹]（消去 Tate 扭曲，并将塔上的作用取逆）。
evalLabel 是对嵌入标号变量作特化。 -/
structure Tower where
  Ω : Type
  [ring : CommRing Ω]
  [alg : Algebra ℤ_[p] Ω]
  [top : TopologicalSpace Ω]
  [compact : CompactSpace Ω]
  [t2 : T2Space Ω]
  [topRing : IsTopologicalRing Ω]
  [smul : ContinuousSMul ℤ_[p] Ω]
  π (n : ℕ) : Ω →ₐ[ℤ_[p]] Layer p n
  step {m n : ℕ} (h : m ≤ n) : Layer p n →ₐ[ℤ_[p]] Layer p m
  step_spec {m n} (h : m ≤ n) (a) :
    step h (MonoidAlgebra.single (reduce p n a) 1) = MonoidAlgebra.single (reduce p m a) 1
  step_π {m n} (h : m ≤ n) (x) : step h (π n x) = π m x
  lc_π (n) : IsLocallyConstant (π n)
  surj_π (n) : Function.Surjective (π n)
  separate {x y} : (∀ n, π n x = π n y) → x = y
  ψ : ℤ_[p]ˣ →* Ωˣ
  continuous_ψ : Continuous ψ
  π_ψ (n a) : π n (ψ a).val =
    MonoidAlgebra.single (reduce p n a⁻¹) (reduce p n a⁻¹).val
  evalLabel (n : ℕ) : Ω →ₐ[ℤ_[p]] Labels p n
  continuous_evalLabel (n g) : Continuous fun x => (evalLabel n x).coeff g
  evalLabel_ψ (n a) : evalLabel n (ψ a).val = MonoidAlgebra.single (reduce p n a) 1

attribute [instance] Tower.ring Tower.alg Tower.top Tower.compact Tower.t2 Tower.topRing Tower.smul

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato
open CategoryTheory Limits AlgebraicGeometry
open Nat (Primes)

namespace Shelf

abbrev Base (p : Primes) := Spec (.of (Localization.Away (p.1 : ℤ)))
abbrev Site (p : Primes) := Scheme.AffineEtale (Base p)
abbrev topology (p : Primes) := Scheme.AffineEtale.topology (Base p)

variable {p : Primes}

/-- 几何泛纤维。（此处的环同态自动是 ℤ[1/p] 代数同态。） -/
abbrev geometric (A : Site p) := A.left.unop →+* AlgebraicClosure ℚ

variable {M : Type} [AddCommGroup M]

def sections (ρ : Γ → M →+ M) (A : Site p) : AddSubgroup (geometric A → M) where
  carrier := {s | ∀ g : Γ, ∀ x, s (g.toRingEquiv.toRingHom.comp x) = ρ g (s x)}
  add_mem' hs ht g x := by rw [Pi.add_apply, Pi.add_apply, hs, ht, map_add]
  neg_mem' hs g x := by rw [Pi.neg_apply, Pi.neg_apply, hs, map_neg]
  zero_mem' g x := (map_zero (ρ g)).symm

def presheaf (p : Primes) (ρ : Γ → M →+ M) : (Site p)ᵒᵖ ⥤ AddCommGrpCat.{0} where
  obj A := .of (sections ρ A.unop)
  map f := AddCommGrpCat.ofHom
    { toFun := fun s => ⟨fun x => s.val (x.comp f.unop.left.unop.hom),
        fun g x => s.property g (x.comp f.unop.left.unop.hom)⟩
      map_add' := fun _ _ => rfl
      map_zero' := rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

end Shelf

def Shelf (p : Primes) : Prop :=
  ∀ {M : Type} [AddCommGroup M] (ρ : Γ → M →+ M),
    Presheaf.IsSheaf (Shelf.topology p) (Shelf.presheaf p ρ)

namespace Shelf

variable {p : Primes} {M N : Type} [AddCommGroup M] [AddCommGroup N]

/-- 离散 Galois 模的作用为 ρ 时的正像。 -/
def sheaf (s : Shelf p) (ρ : Γ → M →+ M) : Sheaf (topology p) AddCommGrpCat.{0} :=
  ⟨presheaf p ρ, s ρ⟩

def H (s : Shelf p) (ρ : Γ → M →+ M) (i : ℕ) : Type :=
  (s.sheaf ρ).H i

instance (s : Shelf p) (ρ : Γ → M →+ M) (i : ℕ) : AddCommGroup (s.H ρ i) :=
  inferInstanceAs (AddCommGroup ((s.sheaf ρ).H i))

def hom (s : Shelf p) {ρ : Γ → M →+ M} {σ : Γ → N →+ N} (f : M →+ N)
    (hf : ∀ g x, f (ρ g x) = σ g (f x)) : s.sheaf ρ ⟶ s.sheaf σ where
  hom := {
    app := fun _ => AddCommGrpCat.ofHom
      { toFun := fun t => ⟨fun x => f (t.val x), fun g x =>
          (congrArg f (t.property g x)).trans (hf g _)⟩
        map_add' := fun _ _ => Subtype.ext (funext fun _ => map_add f _ _)
        map_zero' := Subtype.ext (funext fun _ => map_zero f) }
    naturality := fun _ _ _ => rfl }

def map (s : Shelf p) {ρ : Γ → M →+ M} {σ : Γ → N →+ N}
    (i : ℕ) (f : M →+ N)
    (hf : ∀ g x, f (ρ g x) = σ g (f x)) : s.H ρ i →+ s.H σ i :=
  Sheaf.H.map (s.hom f hf) i

def upper (ρ : Γ → M →+ M) (z : Γ → M) (g : Γ) : M × ℤ →+ M × ℤ where
  toFun v := (ρ g v.1 + v.2 • z g, v.2)
  map_zero' := by simp
  map_add' x y := by
    refine Prod.ext ?_ rfl
    simp only [Prod.fst_add, Prod.snd_add, map_add, add_smul]
    exact add_add_add_comm _ _ _ _

def trivialAction : Γ → ℤ →+ ℤ := fun _ => .id _

def row (s : Shelf p) (ρ : Γ → M →+ M) (z : Γ → M) :
    ShortComplex (Sheaf (topology p) AddCommGrpCat.{0}) where
  X₁ := s.sheaf ρ
  X₂ := s.sheaf (upper ρ z)
  X₃ := s.sheaf trivialAction
  f := s.hom (AddMonoidHom.inl M ℤ) (by intros; simp [upper])
  g := s.hom (AddMonoidHom.snd M ℤ) (by intros; rfl)
  zero := rfl

def one (s : Shelf p) {T : Site p} (ht : IsTerminal T) : (s.sheaf trivialAction).H 0 :=
  (Sheaf.H.equiv₀ _ ht).symm ⟨fun _ => 1, fun _ _ => rfl⟩

def Records (s : Shelf p) (ρ : Γ → M →+ M) (z : Γ → M) (x : s.H ρ 1) : Prop :=
  ∃ h : (s.row ρ z).ShortExact, ∃ (T : Site p) (ht : IsTerminal T),
    (s.one ht).comp h.extClass (zero_add 1) = x

end Shelf

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato

open Nat (Primes)
open scoped Matrix

variable {p : Primes} {ι : Type} [Fintype ι]

namespace Tower

variable (W : Tower p) (s : Shelf p) (σ : Γ → Matrix ι ι W.Ω)

/-- 正像在有限层上的作用。 -/
def atLevel (n : ℕ) (g : Γ) : (ι → Layer p n) →+ (ι → Layer p n) :=
  ((σ g).map (W.π n)).mulVecLin.toAddMonoidHom

def lower (n : ℕ) : (ι → Layer p (n+1)) →+ (ι → Layer p n) where
  toFun v j := W.step (Nat.le_succ n) (v j)
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_zero' := funext fun _ => map_zero _

def scale (n : ℕ) (r : W.Ω) : (ι → Layer p n) →+ (ι → Layer p n) where
  toFun v := W.π n r • v
  map_add' _ _ := smul_add _ _ _
  map_zero' := smul_zero _

def Compatible (i : ℕ) (v : ∀ n, s.H (W.atLevel σ n) i) : Prop :=
  ∀ n, ∃ proof, s.map i (W.lower n) proof (v (n+1)) = v n

/-- 将一个模与逆极限等同。 -/
def IsLimit (i : ℕ) {H : Type} [AddCommGroup H] [Module W.Ω H]
    (proj : ∀ n, H →+ s.H (W.atLevel σ n) i) : Prop :=
  (∀ x, W.Compatible s σ i (fun n => proj n x)) ∧
  (∀ v, W.Compatible s σ i v → ∃! x, ∀ n, proj n x = v n) ∧
  ∀ (n : ℕ) (r : W.Ω) (x : H), ∃ proof,
    s.map i (W.scale n r) proof (proj n x) = proj n (r • x)

def Cycle (P : Places) (z : Γ → ι → W.Ω) : Prop :=
  IsCrossed (fun g x => σ g *ᵥ x) z ∧
    ∀ q, q ≠ p → ∃ x, ∀ g, Inertia q g →
      z (P.loc q g) = σ (P.loc q g) *ᵥ x - x

def Principal (z : Γ → ι → W.Ω) : Prop :=
  ∃ x, ∀ g, z g = σ g *ᵥ x - x

/-- 一次上同调 H¹，含余循环表示。 -/
structure One (P : Places) extends Presentation W.Ω (W.Cycle σ P) (W.Principal σ) where
  proj (n : ℕ) : H →+ s.H (W.atLevel σ n) 1
  limit : W.IsLimit s σ 1 proj
  records (z : Z) (n) : s.Records (W.atLevel σ n) (fun g j => W.π n (z.val g j))
    (proj n (classOf z))

/-- 二次上同调 H²。 -/
structure Two where
  H : Type
  [add : AddCommGroup H]
  [mod : Module W.Ω H]
  proj (n : ℕ) : H →+ s.H (W.atLevel σ n) 2
  limit : W.IsLimit s σ 2 proj

attribute [instance] Two.add Two.mod

variable [DecidableEq ι]

def induced (κ : Γ → ℤ_[p]ˣ) (ρ : Γ →* Matrix ι ι ℤ_[p]) :
    Γ → Matrix ι ι W.Ω :=
  Twist ρ (fun g => (W.ψ (κ g)).val)

def inclusion (A : Matrix ι ι ℤ_[p]) (n : ℕ) :
    (ι → Layer p n) →+ (ι → Layer p n) :=
  (A.map (algebraMap ℤ_[p] (Layer p n))).mulVecLin.toAddMonoidHom

end Tower

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato

open Nat (Primes)
open Filter

-- 在解析坐标和 Tate 坐标中采用赋范域实例和代数闭包实例。
attribute [-instance] CommCStarAlgebra.toNormedCommRing IsDomain.of_isSimpleRing PadicAlgCl.charZero
attribute [local instance 2000] NormedSpace.complexToReal NormedField.toNormedSpace

open scoped Matrix ComplexConjugate Classical

/-! ### Betti 坐标与 Tate 坐标 -/
variable (E : WeierstrassCurve ℚ)

abbrev Points (K : Type) [Field K] [CharZero K] :=
  (E.baseChange K).toAffine.Point

variable {E}

/-- 将域映射作用于一个点。 -/
def mapPoint {K L : Type} [Field K] [Field L] [CharZero K] [CharZero L]
    (f : K →+* L) (x : Points E K) : Points E L :=
  WeierstrassCurve.Affine.Point.map f.toRatAlgHom x

/-- 坐标图上的坐标 −X/Y、Z/Y（不在该图上时返回 none）。 -/
def chart {K : Type} [Field K] [CharZero K] : Points E K → Option (K × K)
  | .zero => some (0, 0)
  | .some x y _ => if y = 0 then none else some (-x/y, 1/y)

attribute [local instance 2000] instPolynormableSpace in
/-- 以 −X/Y 为局部参数、用李坐标表示的指数映射。 -/
def IsExp (speed : ℚ) (f : ℂ →+ Points E ℂ) : Prop :=
  Function.Surjective f ∧
  ∀ a : ℂ, ∃ u v : ℝ → ℂ, HasDerivAt u (speed * a) 0 ∧ HasDerivAt v 0 0 ∧
    ∀ᶠ t in nhds (0 : ℝ), chart (f (t • a)) = some (u t, v t)

def κ (p : Primes) (g : Γ) : ℤ_[p]ˣ :=
  cyclotomicCharacter _ p g.toRingEquiv

variable {p : Primes} {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Qbar := AlgebraicClosure ℚ
abbrev Closure (p : Primes) := AlgebraicClosure ℚ_[p]

/-- Betti 坐标和相应的 Tate 坐标。`period`
将整格与指数映射的核等同。
`torsion v n` 是将 v 模 pⁿ 所对应的周期除以 pⁿ 后再取指数得到的点。 -/
structure Betti (E : WeierstrassCurve ℚ) (p : Primes) (P : Places)
    (ι : Type) [Fintype ι] [DecidableEq ι] where
  two : Fintype.card ι = 2
  J : Matrix ι ι ℤ
  alternating : Jᵀ = -J
  unimodular : IsUnit J.det
  exp : ℂ →+ Points E ℂ
  speed : ℚ
  speed_ne : speed ≠ 0
  isExp : IsExp speed exp
  period : (ι → ℤ) →+ ℂ
  injective : Function.Injective period
  lattice (w : ℂ) : w ∈ period.range ↔ exp w = 0
  torsion : (ι → ℤ_[p]) → ℕ → Points E Qbar
  formula (v n) : ∃ y : ι → ℤ, (∀ i, PadicInt.toZModPow n (v i) = y i) ∧
    mapPoint P.ιInf (torsion v n) = exp (period y / p.val ^ n)
  ρ : Γ →* Matrix ι ι ℤ_[p]
  continuous (i j : ι) : Continuous (fun g => ρ g i j)
  action (g v n) : mapPoint g.toAlgHom.toRingHom (torsion v n) = torsion (ρ g *ᵥ v) n
  pairing (g) :
    let j := J.map (Int.castRingHom ℤ_[p])
    (ρ g)ᵀ * j * ρ g = (κ p g).val • j

variable (W : WeierstrassCurve ℤ)

/-- 整体极小 Weierstrass 模型的假设（椭圆性另作陈述）。 -/
def IsMinimal : Prop :=
  ∀ q : Primes, ((W.baseChange ℚ).baseChange ℚ_[q]).IsMinimal ℤ_[q]

open Polynomial in
/-- 由约化给出的通常欧拉多项式（采用极小方程）。 -/
def euler (q : Primes) : Polynomial ℤ :=
  let U := W.baseChange (ZMod q)
  let N : ℤ := Nat.card U.toAffine.Point
  if U.Δ ≠ 0 then
    1 - C (q.val + 1 - N) * X + C (q.val : ℤ) * X^2
  else
    1 - C (q.val - N) * X

/-- 特征在 q 处的值。仅在 q ≠ p 时使用。 -/
def atPrime {R : Type} [Zero R] (f : ℤ_[p]ˣ → R) (q : Primes) : R :=
  if h : IsUnit (q.val : ℤ_[p]) then f h.unit else 0

/-- 略去 p 处因子的扭曲 L 函数。 -/
def Continues {n : ℕ} (χ : Deck p n →* ℂ) (F : ℂ → ℂ) : Prop :=
  Differentiable ℂ F ∧ ∀ s : ℂ, 3/2 < s.re →
    F s ≠ 0 ∧
    HasProd (fun q => if q = p then 1 else
      (Polynomial.aeval (atPrime (χ ∘ reduce p n) q / (q.val : ℂ)^s) (euler W q))⁻¹) (F s)

/-- 塔中各层共用的坐标和归一化约定如下。
* Betti 坐标、Tate 坐标及配对（`Betti`）。
* 由同一李坐标下对数 s 非零的一点给出的一个 Kummer 余循环 v。
* 符号分别为 e、−e，配对为 2 的 Betti 向量 y、X，其中 y 本原（对每个符号 e）。
* 通过解析延拓得到的 L 函数值。
-/
structure Frame (W : WeierstrassCurve ℤ) (p : Primes) (P : Places)
    (ι : Type) [Fintype ι] [DecidableEq ι] extends Betti (W.baseChange ℚ) p P ι where
  ζ : ℕ → Closure p
  positive (n) : ∃ x, P.ιInf x = Complex.exp (2 * Real.pi * Complex.I / (p.val : ℂ)^n) ∧
    ζ n = P.ι p x
  sample : Points (W.baseChange ℚ) ℚ_[p]
  s : ℚ_[p]
  nonzero : s ≠ 0
  limit : ∃ m : ℕ, 0 < m ∧ ∃ u w : ℕ → ℚ_[p],
    Tendsto (fun n => u n / p.val^n) atTop (nhds (m * (speed * s))) ∧
    Tendsto (fun n => w n / p.val^n) atTop (nhds 0) ∧
    ∀ᶠ n in atTop, chart (p.val^n • m • sample) = some (u n, w n)
  v : Galois ℚ_[p] → ι → ℤ_[p]
  division : ∃ d : ℕ → Points (W.baseChange ℚ) (Closure p),
    d 0 = mapPoint (algebraMap ℚ_[p] _) sample ∧
    ∀ n, p.val • d (n+1) = d n ∧
      ∀ g : Galois ℚ_[p], mapPoint g.toAlgHom.toRingHom (d n) - d n =
        mapPoint (P.ι p) (torsion (v g) n)
  y : ℤ → ι → ℤ
  X : ℤ → ι → ℤ
  signs (e) : e = 1 ∨ e = -1 →
    conj (period (y e)) = e * period (y e) ∧
    conj (period (X e)) = -e * period (X e) ∧
    y e ⬝ᵥ (J *ᵥ X e) = 2 ∧ ∃ w, w ⬝ᵥ y e = 1
  L (n) (χ : Deck p n →* ℂ) : ℂ
  value (n χ) : ∃ F, Continues W χ F ∧ L n χ = F 1

variable {W}

def Frame.pair {P : Places} (F : Frame W p P ι) (a b : ι → ℤ) : ℤ :=
  a ⬝ᵥ (F.J *ᵥ b)

/-- 整体极小模型存在。 -/
def HasModels : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic →
    ∃ (c : WeierstrassCurve.VariableChange ℚ) (W : WeierstrassCurve ℤ),
      W.baseChange ℚ = c • E ∧ (W.baseChange ℚ).IsElliptic ∧ IsMinimal W

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato
open Nat (Primes)
open Filter Topology
open scoped Matrix

variable {p : Primes} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- V ⊗ B_dR 上的对角作用。 -/
def diagonal (P : Places) (ρ : Γ →* Matrix ι ι ℤ_[p])
    {ζ : ℕ → PadicAlgCl p} (B : Fontaine p ζ)
    (g : Galois ℚ_[p]) (a : ι → B.D) : ι → B.D :=
  ((ρ (P.loc p g)).map (fun c => B.scalar c)) *ᵥ (B.gal g ∘ a)

/-- Fil⁰ 中的周期向量 ω，借助 Kummer 映射和配对归一化。
* `x` 是通过取正号的连接映射所定义的指数映射给出的 D_dR 切空间单位向量（模 Fil⁰），
  由对数 s 非零的一点的一个 Kummer 余循环 v 校准。
* ζ 是对应于正向 2πi 的相容单位根系。
* J 为交错配对的矩阵（取列向量，Tate 生成元为 ζ）。
* κ 为分圆特征。 -/
structure Pin (P : Places) (κ : Γ → ℤ_[p]ˣ) (ρ : Γ →* Matrix ι ι ℤ_[p])
    (J : Matrix ι ι ℤ) (ζ : ℕ → PadicAlgCl p)
    (v : Galois ℚ_[p] → ι → ℤ_[p]) (s : ℚ_[p]) where
  B : Fontaine p ζ
  x : ι → B.D
  inv_x (g) : diagonal P ρ B g x = x
  exp : ∃ b : ι → B.D,
    (∀ i, b i ∈ B.cris ∧ B.φ (b i) = b i ∧ b i - B.scalar s * x i ∈ B.plus) ∧
    ∀ g i, diagonal P ρ B g b i - b i = B.scalar (v g i)
  ω : ι → B.D
  inv_ω (g) : diagonal P ρ B g ω = ω
  plus_ω (i) : ω i ∈ B.plus
  pair : B.t * (x ⬝ᵥ ((J.map (Int.castRingHom B.D)) *ᵥ ω)) = 1
  log : Galois ℚ_[p] → ℚ_[p]
  log_spec (g) :
    let a : ℚ_[p] := ((κ (P.loc p g)) : ℤ_[p])
    Tendsto (fun n : ℕ => (a ^ n.factorial - 1) / n.factorial) atTop (𝓝 (log g))

variable {P : Places} {κ : Γ → ℤ_[p]ˣ} {ρ : Γ →* Matrix ι ι ℤ_[p]}
    {J : Matrix ι ι ℤ} {ζ : ℕ → PadicAlgCl p}
    {v : Galois ℚ_[p] → ι → ℤ_[p]} {s : ℚ_[p]}

/-- z 的对偶指数等于 a • ω（a 定义在 ℚp(ζ n) 上）。
在 B_dR^+ 中，借助分圆特征的对数使用
余边界判据。z 在该子群之外的取值无关紧要。 -/
def Pin.Read (d : Pin P κ ρ J ζ v s)
    (n : ℕ) (z : Galois ℚ_[p] → ι → ℚ_[p]) (a : PadicAlgCl p) : Prop :=
  ∃ b : ι → d.B.D, (∀ i, b i ∈ d.B.plus) ∧
    ∀ g : Galois ℚ_[p], g (ζ n) = ζ n → ∀ i,
      d.B.scalar (z g i) =
        d.B.scalar (d.log g) * (d.B.ι a * d.ω i) + (diagonal P ρ d.B g b i - b i)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato
open Nat (Primes)

variable {W : WeierstrassCurve ℤ} {p : Primes} {P : Places}
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- 分圆域的元素（用共轭元列表 d(a)=a(d(1)) 表示），
由其傅里叶系数指定。 -/
structure Ratio (F : Frame W p P ι) (v : ι → ℤ) (n : ℕ) (d : Deck p n → Qbar) : Prop where
  covariance (g : Γ) (a) : g (d a) = d (reduce p n (κ p g) * a)
  fourier (χ : Deck p n →* ℂ) (e : ℤ) : χ (-1) = e →
    F.period (F.y e) * (∑ a, χ a * P.ιInf (d a)) = F.pair (F.y e) v * F.L n χ

/-- 在标号变量上将塔的一个余循环 z 特化到第 n 层（包括
解除扭曲），取 a 处的系数并限制到一个分解群。
只在 ℚp(ζ_{p^n}) 上使用，此时所得仍是余循环。 -/
def label (P : Places) (T : Tower p) (z : Γ → ι → T.Ω) (n : ℕ) (a : Deck p n)
    (g : Galois ℚ_[p]) (i : ι) : ℚ_[p] :=
  (T.evalLabel n (z (P.loc p g) i)).coeff a

/-- 输入 v 上的周期律。分子余循环 z 和分母 b 用来
表示 z/b（假定 b 非零）。与标架中一样，取 ζ 为
对应于正向 2πi 的单位根系。
-/
def PeriodLaw (F : Frame W p P ι) {ζ : ℕ → Closure p}
    (pin : Pin P (κ p) F.ρ F.J ζ F.v F.s)
    (T : Tower p) (v : ι → ℤ) (b : ℤ_[p]) (z : Γ → ι → T.Ω) : Prop :=
  ∀ n, ∃ d, Ratio F v n d ∧
    pin.Read n (label P T z n 1)
      (algebraMap ℚ_[p] _ b * P.ι p (d 1))

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato

open Nat (Primes)
open Filter Topology
open scoped Classical

variable {W : WeierstrassCurve ℤ} {p : Primes} {P : Places}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (F : Frame W p P ι)

/-- 域上的 Kummer 坐标性质。

对于任意参数 `s`，取其某个 p 幂倍数，存在对数为指定值的点
`x` 和乘法群中的元素 `u`
（每个坐标一个），使得这些元素的 Kummer 特征与
`x` 的 Kummer 类的各坐标相同。此外，它们的对数均
由同一个参数乘以系数 `c` 给出。在完备代数闭域
`H` 上，对固定 Cₚ 和 `s` 的自同构
检验这一性质。 -/
def KummerCoordinates {H : Type} [NontriviallyNormedField H] [CharZero H]
    (i : Closure p →+* H) (c : ι → H) : Prop :=
  ∀ s : H, ∃ (m : ℕ) (x : Points (W.baseChange ℚ) H) (u : ι → H),
    let a : H := p.val ^ m * s
    (∃ f g : ℕ → H,
      Tendsto (fun j => f j / p.val^j) atTop (𝓝 (F.speed * a)) ∧
      Tendsto (fun j => g j / p.val^j) atTop (𝓝 0) ∧
      ∀ᶠ j in atTop, chart (p.val^j • x) = some (f j, g j)) ∧
    (∀ k, u k ≠ 0 ∧
      Tendsto (fun j : ℕ => (u k ^ (p.val^j) - 1) / p.val^j) atTop (𝓝 (c k * a))) ∧
    ∀ n : ℕ, ∃ y, p.val^n • y = x ∧
      ∃ v : ι → H, (∀ k, v k ^ (p.val^n) = u k) ∧
        ∀ σ : H ≃+* H, Isometry σ → (∀ b, σ (i b) = i b) → σ s = s →
          ∃ z, mapPoint σ.toRingHom y - y =
              mapPoint (i.comp (P.ι p)) (F.torsion z n) ∧
            ∀ k, σ (v k) / v k = i (F.ζ n) ^ (PadicInt.toZModPow n (z k)).val

/-- `x` 的主部给出 Kummer 坐标。 -/
def KummerPin (d : Pin P (κ p) F.ρ F.J F.ζ F.v F.s) : Prop :=
  ∃ h : ∀ k, d.B.t * d.x k ∈ d.B.plus,
    ∀ (H : Type) [NontriviallyNormedField H] [CharZero H] [IsUltrametricDist H]
        [CompleteSpace H] [IsAlgClosed H] (e : d.B.C →+* H), Isometry e →
      KummerCoordinates F (e.comp d.B.emb) (fun k => e (d.B.θ ⟨_, h k⟩))

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato

open Nat (Primes)
open scoped Matrix

variable {W : WeierstrassCurve ℤ} {p : Primes} {P : Places}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (F : Frame W p P ι)
    (pin : Pin P (κ p) F.ρ F.J F.ζ F.v F.s)
    {T : Tower p} {s : Shelf p}
    (h : T.One s (T.induced (κ p) F.ρ) P)

def lift (v : ι → ℤ) : ι → ℤ_[p] := fun i => v i

/-- 用 Betti 输入上的周期律给出 ζ 系统。取公分母，
并线性提升为在复共轭处取零的余循环。 -/
structure System where
  b : ℤ_[p]
  ne : b ≠ 0
  z : (ι → ℤ_[p]) →ₗ[ℤ_[p]] (Γ → ι → T.Ω)
  mem (v) : z v ∈ h.Z
  vanishes (v) : z v P.c = 0
  rule (v : ι → ℤ) : PeriodLaw F pin T v b (z (lift v))

variable {F pin h}

/-- 上同调类的分子。 -/
def System.value (Z : System F pin h) (v : ι → ℤ_[p]) : h.H :=
  h.classOf ⟨Z.z v, Z.mem v⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato

open Nat (Primes)

open scoped Matrix

namespace Tower

variable {p : Primes} {ι : Type} [Fintype ι] (W : Tower p) (s : Shelf p) [DecidableEq ι]

/-- 给定公分母为 b 的各个类，对所有格作出的长度断言。 -/
def lengthFormula (κ : Γ → ℤ_[p]ˣ) (ρ : Γ →* Matrix ι ι ℤ_[p]) (P : Places)
    (h : W.One s (W.induced κ ρ) P)
    (b : ℤ_[p]) (z : (ι → ℤ_[p]) → h.H) : Prop :=
  ∀ (ρ' : Γ →* Matrix ι ι ℤ_[p]) (A : Matrix ι ι ℤ_[p]),
    A.det ≠ 0 → (∀ g, A * ρ' g = ρ g * A) →
    ∃ (h' : W.One s (W.induced κ ρ') P) (k' : W.Two s (W.induced κ ρ'))
      (f : h'.H →ₗ[W.Ω] h.H),
      (∀ x n, ∃ proof, s.map 1 (inclusion A n) proof (h'.proj n x) = h.proj n (f x)) ∧
        letI : AddCommGroup k'.H := k'.add
        letI : Module W.Ω k'.H := k'.mod
        ∀ (v : Ideal W.Ω) [v.IsPrime], v.height = 1 → (↑(2 : ℕ) : W.Ω) ∉ v →
          Contains (LocalizedModule.map v.primeCompl f)
            (algebraMap W.Ω _ (algebraMap ℤ_[p] W.Ω b))
            (fun x => LocalizedModule.mk (z (A *ᵥ x)) 1)
            (LocalizedModule v.primeCompl k'.H)

end Tower

/-- ℚ 上椭圆曲线的 Kato 分圆主猜想。
将 p 变为可逆元后，周期律确定了各个 ζ 类。对每个
Galois 稳定格，在每个不包含 2 的高度为一的素理想处，
包含关系和长度等式都成立。 -/
theorem kato_main_conjecture :
    HasModels ∧ ∀ W : WeierstrassCurve ℤ, (W.baseChange ℚ).IsElliptic →
      IsMinimal W → ∀ p : Primes,
      ∃ (P : Places) (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
        (F : Frame W p P ι)
        (pin : Pin P (κ p) F.ρ F.J F.ζ F.v F.s)
        (T : Tower p) (s : Shelf p) (h : T.One s (T.induced (κ p) F.ρ) P),
        KummerPin F pin ∧
        Nonempty (System F pin h) ∧
        (∀ (Z Z' : System F pin h) v, ∃ c : ℤ_[p], c ≠ 0 ∧
          algebraMap ℤ_[p] T.Ω (c * Z'.b) • Z.value v =
            algebraMap ℤ_[p] T.Ω (c * Z.b) • Z'.value v) ∧
        ∀ Z : System F pin h,
          T.lengthFormula s (κ p) F.ρ P h Z.b Z.value := by
  sorry

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato

end
