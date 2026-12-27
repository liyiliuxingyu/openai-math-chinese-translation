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

structure Hom (A B : Points R) where
  app {S : Type} [CommRing S] (f : R →+* S) : A.pt f →+ B.pt f
  naturality {S T : Type} [CommRing S] [CommRing T] {f : R →+* S} {g : R →+* T}
      (i : S →+* T) (h : i.comp f = g) (x : A.pt f) :
    app g (A.map i h x) = B.map i h (app f x)

@[instance_reducible]
def bc (A : Points R) (f : R →+* S) : Points S where
  pt g := A.pt (g.comp f)
  map i h := A.map i (by rw [← h]; rfl)

end Points

abbrev Galois (K : Type) [Field K] := Gal(AlgebraicClosure K/K)

abbrev Points.geom (A : Points K) := A.pts (AlgebraicClosure K)

def Points.act (A : Points K) (σ : Galois K) : A.geom →+ A.geom :=
  A.map σ.toAlgHom.toRingHom (RingHom.ext σ.commutes)

/-! ### 局部因子的倒数 -/

open NumberField

abbrev FinitePrime (K : Type) [Field K] [NumberField K] :=
  IsDedekindDomain.HeightOneSpectrum (𝓞 K)
abbrev EulerProduct (K : Type) [Field K] [NumberField K] := FinitePrime K → Polynomial ℂ

section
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

-- 整环、主理想和无挠性的实例均采用与解答中相同的实例。
attribute [-instance] IsPrincipalIdealRing.of_isSimpleRing IsDomain.of_isSimpleRing
  Module.Flat.isTorsionFree in
/-- 无论如何选取，都有 D = det(1 - X · Fr_geom | V^{inertia})。 -/
def IsFactor (v : FinitePrime K)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Galois K → Module.End ℂ V) (D : Polynomial ℂ) : Prop :=
  ∃ _ : FiniteDimensional ℂ V,
  ∀ (w : Prolong v) (φ : Galois K), w.Arithmetic φ →
    ∃ (W : Submodule ℂ V) (f : Module.End ℂ W),
      (∀ x, x ∈ W ↔ ∀ σ, w.Inertia σ → ρ σ x = x) ∧
      (∀ x : W, (f x : V) = ρ (φ⁻¹) x) ∧
      D = f.charpoly.reverse

namespace EulerProduct
variable (D : EulerProduct K)

def factor (v : FinitePrime K) (s : ℂ) : ℂ := ((D v).eval ((q v : ℂ) ^ (-s)))⁻¹

end EulerProduct
end

/-! ### 一次上同调 H¹ -/

def tate (A : Points K) (ℓ : Nat.Primes) : AddSubgroup (ℕ → A.geom) where
  carrier := {x | x 0 = 0 ∧ ∀ n, ℓ.val • x (n+1) = x n}
  zero_mem' := ⟨rfl, fun _ => smul_zero _⟩
  add_mem' := by
    rintro x y ⟨h,h'⟩ ⟨g,g'⟩
    exact ⟨by simp [h,g], fun n => by simp [smul_add, h', g']⟩
  neg_mem' := by
    rintro x ⟨h,h'⟩
    exact ⟨by simp [h], fun n => by simp [h']⟩

variable {A : Points K} {ℓ : Nat.Primes}

def onTate (u : A.geom →+ A.geom) (x : tate A ℓ) : tate A ℓ :=
  ⟨fun n => u (x.val n), by
    obtain ⟨x, h, h'⟩ := x
    exact ⟨by simp [h], fun n => by rw [← map_nsmul]; simp [h']⟩⟩

scoped instance instFactPrimeValNat_oAI (ℓ : Nat.Primes) : Fact ℓ.val.Prime := ⟨ℓ.prop⟩

/-- 借助序列上显式给出的数乘表示 ℤℓ 线性条件。 -/
def IsLinear [Algebra ℚ_[ℓ] ℂ] (f : tate A ℓ →+ ℂ) : Prop :=
  ∀ (a : ℤ_[ℓ]) (x y : tate A ℓ),
    (∀ n, y.val n = (a.toZModPow n).val • x.val n) →
      f y = algebraMap ℚ_[ℓ] ℂ a * f x

/-- H¹(A) = Hom_{ℤℓ}(Tℓ(A), ℂ) 的模型及其上的 Galois 作用。 -/
structure TateDual (A : Points K) (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] where
  V : Type
  [add : AddCommGroup V]
  [moduleC : Module ℂ V]
  [fin : FiniteDimensional ℂ V]
  ρ : Representation ℂ (Galois K) V
  pair : V →ₗ[ℂ] (tate A ℓ →+ ℂ)
  linear (v : V) : IsLinear (pair v)
  perfect (f) : IsLinear f → ∃! v, pair v = f
  galois (σ v x) : pair (ρ σ v) x = pair v (onTate (A.act σ⁻¹) x)

attribute [instance] TateDual.add TateDual.moduleC TateDual.fin

variable [NumberField K]

def IsEulerProduct (A : Points K) (D : EulerProduct K) : Prop :=
  ∀ (v : FinitePrime K) (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ],
    ¬ ℓ.val ∣ q v → ∀ H : TateDual A ℓ, IsFactor v H.ρ (D v)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian

attribute [-instance] CategoryTheory.catToReflQuiver

open NumberField

variable {K : Type} [Field K]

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

/-- 局部分裂的连续余循环模去余边界。 -/
def Sha : Type :=
  Quot (fun z z' : {z // LocallySplit A C z} =>
    ∃ x : A.geom, ∀ σ, z.val σ - z'.val σ = A.act σ x - x)

end

/-! ## 高度配对 -/

/-- 环面，采用加法记号。所用直积的指标集含有一个
或两个元素。 -/
@[instance_reducible]
def torus (K : Type) [Field K] (ι : Type) : Points K where
  pt {S} _ _ := ι → Additive Sˣ
  group _ := inferInstance
  map i _ :=
    { toFun := fun x j => (Units.map i.toMonoidHom).toAdditive (x j)
      map_zero' := by ext1; exact map_zero (Units.map i.toMonoidHom).toAdditive
      map_add' := by
        intro x y; ext1 j
        exact map_add (Units.map i.toMonoidHom).toAdditive (x j) (y j) }

/-- 交换群概形的扩张（关于 fpqc 拓扑正合）。 -/
structure Extension (A : Points K) (ι : Type) where
  G : Points K
  model : Nonempty G.Model
  i : (torus K ι).Hom G
  p : G.Hom A
  injective {S : Type} [CommRing S] (f : K →+* S) : Function.Injective (i.app f)
  exact {S : Type} [CommRing S] (f : K →+* S) (x : G.pt f) :
    p.app f x = 0 ↔ ∃ u, i.app f u = x
  surjective {S : Type} [CommRing S] (f : K →+* S) (x : A.pt f) :
    ∃ (T : Type) (_ : CommRing T) (j : S →+* T), j.FaithfullyFlat ∧
      ∃ y, p.app (j.comp f) y = A.map j rfl x

namespace Extension

variable {A : Points K}

/-- 沿着指数为 m 的特征，将 E 推出得到 F。 -/
def Push {ι : Type} [Fintype ι] (E : Extension A ι)
    (m : ι → ℤ) (F : Extension A Unit) : Prop :=
  ∃ u : E.G.Hom F.G,
    (∀ {S : Type} [CommRing S] (f : K →+* S) x,
      F.p.app f (u.app f x) = E.p.app f x) ∧
    ∀ {S : Type} [CommRing S] (f : K →+* S) (x : ι → Additive Sˣ),
      u.app f (E.i.app f x) = F.i.app f (fun _ => ∑ j, m j • x j)

/-- 表示相同的扩张类。一个在两个端项上都诱导恒等映射的映射
自动是同构。 -/
def Same (E F : Extension A Unit) : Prop := Push E (fun _ => 1) F

/-- Baer 和。从某个双重扩张出发，分别投影得到 E、F，
而作乘法得到 H。 -/
def Plus (E F H : Extension A Unit) : Prop :=
  ∃ B : Extension A (Fin 2),
    Push B ![1,0] E ∧ Push B ![0,1] F ∧ Push B ![1,1] H

end Extension

/-- 对偶簇的有理点，采用标准的
Barsotti–Weil 刻画给出。 -/
structure Dual (A : Points K) where
  D : Type
  [add : AddCommGroup D]
  ext : D → Extension A Unit
  classifies (E) : ∃! y, Extension.Same E (ext y)
  plus (y z) : (ext y).Plus (ext z) (ext (y+z))

attribute [instance] Dual.add

variable {A : Points K}

abbrev Points.rational (A : Points K) := A.pts K

/-- 以 Gₘ 为核的扩张上的局部对数范数。在来自仿射检验概形的
族上（特别是在仿射图上）检验连续性。 -/
structure LocalLog (E : Extension A Unit) (L : Local K) where
  log : E.G.pts L.F →+ ℝ
  norm (u : L.Fˣ) : log (E.i.app _ (fun _ => .ofMul u)) = Real.log ‖(u : L.F)‖
  continuous {S : Type} [CommRing S] (f : K →+* S) (x : E.G.pt f)
      {Z : Type} [TopologicalSpace Z] (j : Z → S →+* L.F)
      (h : ∀ z, (j z).comp f = algebraMap K L.F) :
    (∀ a, Continuous fun z => j z a) →
      Continuous (fun z => log (E.G.map (j z) (h z) x))

def LocalLog.term {E : Extension A Unit} {L : Local K} (l : LocalLog E L)
    (z : E.G.rational) : ℝ :=
  L.degree * l.log (E.G.map (algebraMap K L.F) rfl z)

section
variable [NumberField K]

/-- Poincaré 高度配对（不除以域的次数）。
为求在 (x, y) 上的值，将 x 提升至 y 给出的扩张，取
各局部对数范数加权和的相反数。 -/
def IsHeight (C : Completions K) (D : Dual A) (H : A.rational → D.D → ℝ) : Prop :=
  ∀ (y : D.D) (l : ∀ v, LocalLog (D.ext y) (C.atPlace v))
    (z : (D.ext y).G.rational),
    H ((D.ext y).p.app _ z) y = - ∑ᶠ v, (l v).term z

end

/-! ## Néron 模型 -/

variable {R S : Type} [CommRing R] [CommRing S]

section
open CategoryTheory AlgebraicGeometry

/-- A 在 R 上的 Néron 模型（我们取 R 为局部域的
整数环）。最后一个条件是映射性质，即将从光滑概形出发的态射
限制到泛纤维上所给出的映射是双射。 -/
structure Neron (R : Type) [CommRing R] [Algebra R K] (A : Points K) where
  G : Points R
  model : G.Model
  smooth : Smooth model.obj.hom
  separated : IsSeparated model.obj.hom
  qc : QuasiCompact model.obj.hom
  generic : (G.bc (algebraMap R K)).Hom A
  iso {S : Type} [CommRing S] (f : K →+* S) : Function.Bijective (generic.app f)
  mapping (X : Over (Spec (.of R))) : Smooth X.hom →
    Function.Bijective (fun u : X ⟶ model.obj =>
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).map u)

end

abbrev Neron.special [Algebra R K] [IsLocalRing R] (N : Neron R A) :=
  N.G.bc (IsLocalRing.residue R)

namespace Points.Model

variable (m : A.Model)

attribute [local instance 2000] ValuationRing.isLocalRing EuclideanDomain.toNontrivial in
def support (x : A.geom) : m.obj.left :=
  (m.equiv _ x).left (IsLocalRing.closedPoint _)

/-- 判断是否属于单位连通分支。取基域上的零点连通分支
（等价地，也可取几何连通分支，因为单位连通分支
是几何连通的）。 -/
def Neutral (x : A.geom) : Prop :=
  m.support x ∈ connectedComponent (m.support 0)

/-- 分支群的有理点，即几何分支群中
在 Galois 作用下不变的元素。 -/
def ComponentPoints : Type :=
  Quot (fun x y : {x : A.geom // ∀ σ, m.Neutral (A.act σ x - x)} =>
    m.Neutral (x.val - y.val))

end Points.Model

section
variable (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F]

def integers : ValuationSubring F where
  carrier := {x | ‖x‖ ≤ 1}
  zero_mem' := norm_zero.trans_le zero_le_one
  one_mem' := norm_one.le
  mul_mem' hx hy := (norm_mul _ _).trans_le (_root_.le_trans (_root_.mul_le_of_le_one_left (norm_nonneg _) hx) hy)
  neg_mem' hx := (norm_neg _).trans_le hx
  add_mem' hx hy := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)
  mem_or_inv_mem' x := by
    change ‖x‖ ≤ 1 ∨ ‖x⁻¹‖ ≤ 1
    exact (le_total ‖x‖ 1).imp id fun h =>
      (norm_inv x).trans_le (inv_le_one_of_one_le₀ h)

end

/-! ## 周期 -/

variable {d : ℕ}

namespace Points

set_option backward.isDefEq.respectTransparency false in
/-- 对偶数上的系数变换，将 ε 映为 a·ε。 -/
def jetMap (f : R →+* S) (a : S) : DualNumber R →+* DualNumber S where
  toFun x := ⟨f x.fst, a * f x.snd⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' _ _ := by ext <;> simp [mul_add]
  map_mul' _ _ := by ext <;> simp; ring

abbrev Jet (G : Points R) := G.pts (DualNumber R)

def Tangent (G : Points R) (x : G.Jet) : Prop :=
  G.map (g := RingHom.id R) (TrivSqZeroExt.fstHom R R R).toRingHom rfl x = 0

def extend (G : Points R) (f : R →+* S) (a : S) : G.Jet →+ (G.bc f).Jet :=
  G.map (jetMap f a) (by
    ext
    · rfl
    · change a * f 0 = 0
      simp)

/-- 李代数上以 S 中元素为系数的线性组合。 -/
def lincomb (G : Points R) (b : Fin d → G.Jet) (f : R →+* S) (v : Fin d → S) :
    (G.bc f).Jet :=
  ∑ i, G.extend f (v i) (b i)

structure LieBasis (G : Points R) (d : ℕ) where
  b : Fin d → G.Jet
  tangent (i) : G.Tangent (b i)
  coords (x) : G.Tangent x → ∃! v, G.lincomb b (.id R) v = x

end Points

open Points

/-- 有限素位处的数据包括 Néron 模型、其特殊纤维的概形
表示和 Néron 李格的一组基。M 的各行是这组
基在选定整体基下的坐标。 -/
structure FinData (b : A.LieBasis d)
    (F : Type) [Field F] [Algebra K F]
    (R : Type) [CommRing R] [IsLocalRing R] [Algebra R F] where
  N : Neron R (A.over F)
  special : N.special.Model
  basis : N.G.LieBasis d
  M : Matrix (Fin d) (Fin d) F
  eqn (i) :
    A.lincomb b.b (algebraMap K F) (M i) =
      N.generic.app _ (N.G.extend (algebraMap R F) 1 (basis.b i))

open Filter

section
variable (F : Type) [RCLike F]

attribute [local instance 2000] instPolynormableSpace in
attribute [-instance] NormedDivisionRing.toDivisionRing in
/-- G(F) 中在零点处的一阶射流为 x 的实曲线。
在零点附近，由一个仿射 F 概形上的曲线给出这样的实例，
其 F 值坐标函数具有指定的一阶射流。 -/
def Velocity (G : Points F) (c : ℝ → G.rational) (x : G.Jet) : Prop :=
  ∃ (S : Type) (_ : CommRing S) (_ : Algebra F S) (y : G.pts S)
    (a : ℝ → S →ₐ[F] F) (j : S →ₐ[F] DualNumber F),
    (∀ s, a 0 s = (j s).fst ∧ HasDerivAt (fun t => a t s) (j s).snd 0) ∧
    (∀ᶠ t in nhds 0, G.map (a t).toRingHom (a t).comp_algebraMap y = c t) ∧
    G.map j.toRingHom j.comp_algebraMap y = x

/-- 阿基米德素位处的数据。用选定的整体李代数基的坐标表示
指数映射，即一个加性映射，它在每条过零点的直线上的
速度均为指定值。
`P` 是一组实基，同时也是周期格的一组整基。 -/
structure InfData (b : A.LieBasis d) [Algebra K F] where
  exp : (Fin d → F) →+ (A.over F).rational
  velocity (v) : Velocity F (A.over F) (fun t => exp (t • v))
    (A.lincomb b.b (algebraMap K F) v)
  n : ℕ
  P : Module.Basis (Fin n) ℝ (Fin d → F)
  lattice (x) : exp x = 0 ↔ x ∈ Submodule.span ℤ (Set.range P)

/-- 利用实迹形式给出的体积因子。
等价地，在每个实坐标上采用勒贝格测度，
在每个复坐标上采用两倍勒贝格测度，因为该形式在实坐标下
的矩阵为 [1]，在复坐标下的矩阵为 diag(2,-2)。我们取
周期平行多面体的体积（即指数映射的像的测度），
再乘以指数，得到整个群的测度。 -/
def archFactor [Algebra K F] {b : A.LieBasis d} (D : InfData F b) : ℝ :=
  let gram := Matrix.of fun i j => Algebra.trace ℝ F (∑ k, D.P i k * D.P j k)
  Real.sqrt |gram.det| * D.exp.range.index

end

variable [NumberField K]

/-- 各素位处的局部选择。 -/
structure LocalData (C : Completions K) (b : A.LieBasis d) where
  finite (v : FinitePrime K) :
    FinData b (C.finite v).F (integers (C.finite v).F)
  infinite (v : InfinitePlace K) :
    letI := (C.infinite v).rc
    letI := (C.infinite v).alg
    InfData (C.infinite v).F b

namespace LocalData

variable {C : Completions K} {b : A.LieBasis d} (Y : LocalData C b)

def tamagawa (v : FinitePrime K) : ℕ :=
  Nat.card (Y.finite v).special.ComponentPoints

def finiteFactor (v : FinitePrime K) : ℝ :=
  ‖(Y.finite v).M.det‖ ^ (C.finite v).degree

def infiniteFactor (v : InfinitePlace K) : ℝ :=
  letI := (C.infinite v).rc
  letI := (C.infinite v).alg
  archFactor _ (Y.infinite v)

/-- 关于用 b 归一化的最高次微分形式的周期。 -/
def period : ℝ :=
  (Real.sqrt |(NumberField.discr K : ℝ)| ^ d)⁻¹ *
    (∏ᶠ v, Y.infiniteFactor v) *
    (∏ᶠ v, Y.finiteFactor v)

end LocalData

/-! ## 算术常数 -/

def Points.rank (A : Points K) : ℕ := Module.finrank ℤ A.rational

def torsionOrder (M : Type) [AddCommGroup M] : ℕ :=
  Nat.card (Submodule.torsion ℤ M)

section
attribute [local instance high] Submodule.Quotient.module Submodule.Quotient.instSMul

def BasisModTorsion {r : ℕ} {M : Type} [AddCommGroup M] (P : Fin r → M) : Prop :=
  ∃ b : Module.Basis (Fin r) ℤ (M ⧸ Submodule.torsion ℤ M),
    ∀ i, b i = (Submodule.torsion ℤ M).mkQ (P i)

end

structure HeightData (C : Completions K) (dual : Dual A) where
  P : Fin A.rank → A.rational
  Q : Fin A.rank → dual.D
  height : A.rational → dual.D → ℝ
  P_basis : BasisModTorsion P
  Q_basis : BasisModTorsion Q
  height_eq : IsHeight C dual height

def HeightData.regulator {C : Completions K} {dual : Dual A} (Z : HeightData C dual) : ℝ :=
  |(Matrix.of fun i j => Z.height (Z.P i) (Z.Q j)).det|

structure Arithmetic (A : Points K) where
  C : Completions K
  d : ℕ
  b : A.LieBasis d
  Y : LocalData C b
  dual : Dual A
  Z : HeightData C dual

/-- BSD 算术常数。 -/
def Arithmetic.B (X : Arithmetic A) : ℝ :=
  X.Y.period * X.Z.regulator * Nat.card (Sha A X.C) /
    ((torsionOrder A.rational : ℝ) * torsionOrder X.dual.D) *
    ∏ᶠ v, (X.Y.tamagawa v : ℝ)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian

end
end

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.AbelianVariety

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian

variable {K : Type} [Field K] [NumberField K]

/-- 欧拉乘积在绝对收敛半平面上收敛到 L，
且 L 在开半平面 Re s > 1 上以及点 s = 1 处解析。 -/
def IsHasseWeilLFunction (A : Points K) (L : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ L {s | 1 < s.re ∨ s = 1} ∧
    ∃ D, IsEulerProduct A D ∧ ∀ s : ℂ, 3/2 < s.re →
      HasProd (fun v => D.factor v s) (L s)

/-- 数域上阿贝尔簇的强 BSD 猜想。无论如何选取
算术数据，都得到同一个正的首项系数。 -/
theorem birchSwinnertonDyer (A : Points K) (hA : A.IsAV) :
    Module.Finite ℤ A.rational ∧ (∀ C, Finite (Sha A C)) ∧
    Nonempty (Arithmetic A) ∧ (∃ L, IsHasseWeilLFunction A L) ∧
    ∃ c : ℝ, 0 < c ∧ (∀ X : Arithmetic A, X.B = c) ∧
      ∀ L, IsHasseWeilLFunction A L →
        analyticOrderAt L 1 = A.rank ∧ iteratedDeriv A.rank L 1 / A.rank.factorial = (c : ℂ) := by
  sorry

end OAI.AlgebraicGeometry.AbelianVariety

end
