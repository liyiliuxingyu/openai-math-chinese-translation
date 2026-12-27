module
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
public import Mathlib

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian

set_option autoImplicit false

-- 采用与概形定义相同的范畴实例。
attribute [-instance] CategoryTheory.catToReflQuiver

/-! ### 阿贝尔簇 -/

/-- 交换群概形在一个环上取值的点集（目前仅给出数据）。 -/
structure Points (R : Type) [CommRing R] where
  pt {S : Type} [CommRing S] : (R →+* S) → Type
  [group {S : Type} [CommRing S] (f : R →+* S) : AddCommGroup (pt f)]
  map {S T : Type} [CommRing S] [CommRing T] {f : R →+* S} {g : R →+* T} :
    (i : S →+* T) → i.comp f = g → pt f →+ pt g

attribute [instance] Points.group

variable {R S : Type} [CommRing R] [CommRing S] {K : Type} [Field K]

namespace Points

abbrev pts (A : Points R) (S : Type) [CommRing S] [Algebra R S] := A.pt (algebraMap R S)

open AlgebraicGeometry CategoryTheory

abbrev affine (f : R →+* S) : Over (Spec (.of R)) :=
  Over.mk (Spec.map (CommRingCat.ofHom f))

/-- 由概形表示。这尤其保证了函子性。
这里的概形和取点所用的代数均位于宇宙层级 0。 -/
structure Model (A : Points R) where
  obj : Over (Spec (.of R))
  equiv {S : Type} [CommRing S] (f : R →+* S) : A.pt f ≃ (affine f ⟶ obj)
  naturality {S T : Type} [CommRing S] [CommRing T] {f : R →+* S} {g : R →+* T}
      (i : S →+* T) (h : i.comp f = g) (x : A.pt f) :
    (equiv g (A.map i h x)).left = Spec.map (CommRingCat.ofHom i) ≫ (equiv f x).left

/-- 阿贝尔簇是域上的固有、光滑且几何整的
交换群概形。 -/
def IsAV (A : Points K) : Prop :=
  ∃ m : A.Model, IsProper m.obj.hom ∧ Smooth m.obj.hom ∧ GeometricallyIntegral m.obj.hom

@[instance_reducible]
def bc (A : Points R) (f : R →+* S) : Points S where
  pt g := A.pt (g.comp f)
  map i h := A.map i (by rw [← h]; rfl)

end Points

abbrev Galois (K : Type) [Field K] := Gal(AlgebraicClosure K/K)

abbrev Points.geom (A : Points K) := A.pts (AlgebraicClosure K)

def Points.act (A : Points K) (σ : Galois K) : A.geom →+ A.geom :=
  A.map σ.toAlgHom.toRingHom (RingHom.ext σ.commutes)

open NumberField

abbrev FinitePrime (K : Type) [Field K] [NumberField K] :=
  IsDedekindDomain.HeightOneSpectrum (𝓞 K)

scoped instance instFactPrimeValNat_oAI (ℓ : Nat.Primes) : Fact ℓ.val.Prime := ⟨ℓ.prop⟩

/-! ## 完备化 -/

section
variable [NumberField K]

/-- 在有限素位 v 处的完备化。其范数是 p 进范数的延拓。 -/
structure FiniteLocal (v : FinitePrime K) where
  F : Type
  [field : NontriviallyNormedField F]
  [ultra : IsUltrametricDist F]
  [alg : Algebra K F]
  p : Nat.Primes
  [padicAlg : NormedAlgebra ℚ_[p] F]
  [finite : FiniteDimensional ℚ_[p] F]
  dense : DenseRange (algebraMap K F)
  place (x : K) : ‖algebraMap K F x‖ ≤ 1 ↔ v.valuation K x ≤ 1

attribute [instance] FiniteLocal.field FiniteLocal.ultra FiniteLocal.alg FiniteLocal.padicAlg FiniteLocal.finite

/-- 无穷素位处的完备化（同构于 ℝ 或 ℂ）。 -/
structure InfiniteLocal (v : InfinitePlace K) where
  F : Type
  [rc : RCLike F]
  [alg : Algebra K F]
  dense : DenseRange (algebraMap K F)
  place (x : K) : ‖algebraMap K F x‖ = v x

structure Completions (K : Type) [Field K] [NumberField K] where
  finite : ∀ v : FinitePrime K, FiniteLocal v
  infinite : ∀ v : InfinitePlace K, InfiniteLocal v

end

/-- 在有限素位和无穷素位之间切换，避免重复。 -/
structure Local (K : Type) [Field K] where
  F : Type
  [field : NontriviallyNormedField F]
  [alg : Algebra K F]
  degree : ℕ

attribute [instance] Local.field Local.alg

section
variable [NumberField K]

abbrev PlaceIndex (K : Type) [Field K] [NumberField K] := FinitePrime K ⊕ InfinitePlace K

def FiniteLocal.degree {v : FinitePrime K} (M : FiniteLocal v) : ℕ :=
  Module.finrank ℚ_[M.p] M.F

def Completions.atPlace (C : Completions K) : PlaceIndex K → Local K
  | .inl v => ⟨(C.finite v).F, (C.finite v).degree⟩
  | .inr v =>
    letI := (C.infinite v).rc
    letI := (C.infinite v).alg
    ⟨(C.infinite v).F, Module.finrank ℝ (C.infinite v).F⟩

end

/-! ## Tate–Shafarevich 群 -/

abbrev Points.over (A : Points K) (L : Type) [Field L] [Algebra K L] :=
  A.bc (algebraMap K L)

def Split (A : Points K) (z : Galois K → A.geom)
    (L : Type) [Field L] [Algebra K L] : Prop :=
  ∀ (i : AlgebraicClosure K →+* AlgebraicClosure L)
    (h : i.comp (algebraMap _ _) = (algebraMap L _).comp (algebraMap K L)),
    ∃ y : (A.over L).geom, ∀ (σ : Galois K) (τ : Galois L),
      (∀ a, i (σ a) = τ (i a)) → A.map i h (z σ) = (A.over L).act τ y - y

section
variable [NumberField K] (A : Points K) (C : Completions K)

structure LocallySplit (z : Galois K → A.geom) : Prop where
  continuous : IsLocallyConstant z
  cocycle (σ τ : Galois K) : z (σ * τ) = z σ + A.act σ (z τ)
  split (v : PlaceIndex K) : Split A z (C.atPlace v).F

end

/-- 每个有限阿贝尔 p 群都可实现为 ℚ 上某个阿贝尔簇的
Tate–Shafarevich 群的整个 p 准素部分。
商群 Z/B 是在各处局部平凡的连续
1 余循环所成的群模去余边界所得的群。 -/
theorem prescribed_sha (p : Nat.Primes) (D : Type) [AddCommGroup D] [Finite D]
    (hD : ∃ n : ℕ, Nat.card D = p.val ^ n) :
    ∃ A : Points ℚ, A.IsAV ∧ Nonempty (Completions ℚ) ∧
      ∀ C : Completions ℚ, ∃ (Z : AddSubgroup (Galois ℚ → A.geom)) (B : AddSubgroup Z),
        (∀ z, z ∈ Z ↔ LocallySplit A C z) ∧
        (∀ z : Z, z ∈ B ↔ ∃ x : A.geom, ∀ σ, z.val σ = A.act σ x - x) ∧
        Nonempty (D ≃+ AddCommGroup.primaryComponent (Z ⧸ B) p.val) := by
  sorry

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian

end
end
