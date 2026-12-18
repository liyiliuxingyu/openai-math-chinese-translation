module
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
public import Mathlib

/-!
# 次数有界情形下的有效截断高度不等式

要求存在同一个定义在有限编码上的偏递归函数，对每个满足约定条件的
输入都停机，并返回一个开片指标、一个多项式和一个正整数常数。
例外集是该开片的补集与该多项式在开片上的零点集之并。
在正维情形下，另有一个函数可以接受任意指定的整数常数，
并返回一个开片指标和一个多项式。

每个几何问题都能用这样的输入编码表示。

这些定义分布在库中的若干模块内。在相应的模块分界处
清空 Lean 的辅助引理缓存，可以使定义中各个证明的名称
在两套环境中保持一致。
-/

-- 概形态射使用与证明实现中相同的实例。
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

/-! ## 茎、环值点与仿射坐标 -/

@[expose] public section

noncomputable section

open CategoryTheory

namespace AlgebraicGeometry

universe u

namespace Scheme

variable (X : Scheme.{u})

/-- 结构层的茎。为提高性能而另设此别名。 -/
def Os (x : X) : Type u := X.presheaf.stalk x

instance (x : X) : CommRing (X.Os x) :=
  inferInstanceAs <| CommRing (X.presheaf.stalk x)

/-- 正则函数的芽。 -/
def germOs (U : X.Opens) (x : X) (hx : x ∈ U) : Γ(X, U) →+* X.Os x :=
  (X.presheaf.germ U x hx).hom

/-- 原始函数在每一点处的值属于该点的茎。 -/
abbrev Raw : Type u := (x : X) → X.Os x

/-- 原始函数在一点处的正则性。 -/
def RegAt (x : X) (s : X.Raw) : Prop :=
  ∃ (U : X.Opens) (_ : x ∈ U) (t : Γ(X, U)), ∀ y hy, s y = X.germOs U y hy t

def RegOn (U : Set X) (s : X.Raw) : Prop :=
  ∀ x ∈ U, X.RegAt x s

def unitOpen (s : X.Raw) : X.Opens :=
  ⟨interior {x | IsUnit (s x)}, isOpen_interior⟩

variable {X} {Y : Scheme.{u}} (f : X ⟶ Y)

/-- 茎之间的映射。 -/
def Hom.mapOs (x : X) : Y.Os (f x) →+* X.Os x :=
  (f.stalkMap x).hom

/-- 原始函数的拉回。 -/
def Hom.rawMap : Y.Raw →+* X.Raw where
  toFun s x := f.mapOs x (s (f x))
  map_zero' := funext fun _ ↦ map_zero _
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_one' := funext fun _ ↦ map_one _
  map_mul' _ _ := funext fun _ ↦ map_mul _ _ _

end Scheme

section

variable {X Y : Scheme.{u}}
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]

/-- Sp 是直接对未封装的交换环取 Spec 的简写。 -/
abbrev Sp (R : Type u) [CommRing R] : Scheme.{u} := Spec (.of R)

/-- 环同态在两个未封装的环的谱之间诱导的概形态射。 -/
def Sp.map (f : A →+* B) : Sp B ⟶ Sp A :=
  Spec.map (CommRingCat.ofHom f)

/-- X 的一个 A 值点是从 Spec A 到 X 的态射。 -/
structure Scheme.pt (X : Scheme.{u}) (A : Type u) [CommRing A] where
  hom : Sp A ⟶ X

/-- 概形态射诱导的点集之间的映射。 -/
def Scheme.Hom.pt (f : X ⟶ Y) (x : X.pt A) : Y.pt A :=
  ⟨x.hom ≫ f⟩

/-- 环同态对 X 的环值点的作用。 -/
def Scheme.pt.map (x : X.pt A) (f : A →+* B) : X.pt B :=
  ⟨Sp.map f ≫ x.hom⟩

namespace Sp

/-- 给定由未封装的环构造的两个仿射概形之间的态射，
提取与它对应的环同态。 -/
def pre (f : Sp B ⟶ Sp A) : A →+* B :=
  (Spec.preimage f).hom

end Sp

def Sp.pt (f : R →+* A) : (Sp R).pt A :=
  ⟨Sp.map f⟩

def Scheme.pt.toRingHom (x : (Sp R).pt A) : R →+* A :=
  Sp.pre x.hom

end

variable {X Y : Scheme.{u}}
variable {A B R : Type u} [CommRing A] [CommRing B] [CommRing R]

namespace Scheme

/-- y 处以该点的茎为值环的典范局部点。 -/
def ptOs (X : Scheme.{u}) (y : X) : X.pt (X.Os y) := ⟨X.fromSpecStalk y⟩

namespace pt

variable [IsLocalRing A] [IsLocalRing B]

/-- 局部环值点的支点，即该局部环的谱的闭点的像。 -/
def support (x : X.pt A) : X := x.hom (IsLocalRing.closedPoint A)

/-- 在茎上求值。 -/
def evalOs (x : X.pt A) : X.Os x.support →+* A :=
  (stalkClosedPointTo x.hom).hom

/-- 对原始函数求值。 -/
def eval (x : X.pt A) : X.Raw →+* A :=
  x.evalOs.comp (Pi.evalRingHom X.Os x.support)

end pt
end Scheme

namespace Sp

/-- 由坐标环的元素在相应仿射概形上定义的原始函数。 -/
def raw : R →+* (Sp R).Raw :=
  RingHom.pi fun x => ((Sp R).ptOs x).toRingHom

/-- 由 R 的元素经 ΓSpecIso 定义的整体截面。 -/
def global : R ≃+* Γ(Sp R, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of R)).symm.commRingCatIsoToRingEquiv

end Sp

namespace Scheme.Hom

/-- 将仿射坐标环中的元素作为原始函数拉回。 -/
def spCoord (f : X ⟶ Sp R) : R →+* X.Raw :=
  f.rawMap.comp Sp.raw

end Scheme.Hom

open MvPolynomial

/-- 配有一组有限代数生成元的仿射开集。各坐标都是在此开集上
正则的原始函数。生成条件表述为在此开集上相等，
也就是说，作为截面确实相等。 -/
structure AChart (f : X ⟶ Sp R) where
  U : X.Opens
  aff : IsAffineOpen U
  I : Type u
  [finite : Fintype I]
  [dec : DecidableEq I]
  z : I → X.Raw
  reg (i : I) : X.RegOn U (z i)
  gen (s : X.Raw) (hs : X.RegOn U s) : ∃ p : MvPolynomial I R,
    ∀ x ∈ U, eval₂ f.spCoord z p x = s x

attribute [instance] AChart.finite AChart.dec

namespace AChart

variable {f : X ⟶ Sp R} (c : AChart f)

/-- 将多项式视为原始函数。 -/
def eval : MvPolynomial c.I R →+* X.Raw := eval₂Hom f.spCoord c.z

/-- 局部环值点的坐标。 -/
def ev [IsLocalRing A] (x : X.pt A) (i : c.I) : A :=
  x.eval (c.z i)

variable (f : X ⟶ Sp R)
variable {I : Type*} (z : I → X.Raw)

def Gen (V : X.Opens) : Prop :=
  ∀ s : X.Raw, X.RegOn V s → ∃ p : MvPolynomial I R,
    ∀ x ∈ V, eval₂ f.spCoord z p x = s x

end AChart

end AlgebraicGeometry

/-! ## 齐次坐标 -/

namespace AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

def PSpace (ι : Type) : Scheme.{0} :=
  Proj (MvPolynomial.homogeneousSubmodule ι ℤ)

end AlgebraicGeometry

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

namespace AlgebraicGeometry.PSpace

open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

variable {ι : Type}

local notation "𝒜" => homogeneousSubmodule ι ℤ

/-- Xᵢ 非零的标准开集及其上的截面 Xⱼ/Xᵢ。 -/
def coordinateRatio (i j : ι) : Σ U : (PSpace ι).Opens, Γ(PSpace ι, U) :=
  ⟨Proj.basicOpen 𝒜 (X i), Proj.awayToSection 𝒜 (X i) (HomogeneousLocalization.mk
    ⟨1, ⟨X j, isHomogeneous_X _ _⟩, ⟨X i, isHomogeneous_X _ _⟩, Submonoid.mem_powers _⟩)⟩

/-- 在每个局部环上，齐次坐标都与标准坐标比相容。 -/
def HasCoordinates {R : Type} [CommRing R] (x : (PSpace ι).pt R) (v : ι → R) : Prop :=
  Ideal.span (Set.range v) = ⊤ ∧
    ∀ {T : Type} [CommRing T] [IsLocalRing T] (f : R →+* T) (i j : ι),
      let r := coordinateRatio i j
      ∀ h : ⊤ ≤ (x.map f).hom ⁻¹ᵁ r.1,
        f (v i) * Sp.global.symm ((x.map f).hom.appLE _ _ h r.2) = f (v j)

end AlgebraicGeometry.PSpace

/-! ## 数域及其有限位 -/

namespace OAI.NumberTheory.Transcendence.Arith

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

end OAI.NumberTheory.Transcendence.Arith

namespace OAI.NumberTheory.Transcendence.Arith

open NumberField IsDedekindDomain
open scoped Classical

variable (K : Type*) [Field K] [NumberField K]

/-- 以素理想表示的有限位。使用 abbrev
以便采用点记法。 -/
abbrev FinPlace := HeightOneSpectrum (𝓞 K)

variable {K}
variable {L : Type*} [Field L] [NumberField L]

namespace FinPlace

/-- 沿域嵌入限制有限位。 -/
def comap (g : K →+* L) (w : FinPlace L) : FinPlace K :=
  letI := g.toAlgebra
  HeightOneSpectrum.under _ w

end FinPlace
end OAI.NumberTheory.Transcendence.Arith

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

/-! ## 线丛、典范类与点的定义域 -/

namespace OAI.NumberTheory.Vojta

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter NumberField
open scoped Classical nonZeroDivisors TensorProduct

variable {X Y : Scheme.{0}} {k : Type} [Field k]

abbrev sp (R : Type) [CommRing R] := Spec (.of R)
abbrev spMap {R S : Type} [CommRing R] [CommRing S] (h : R →+* S) : sp S ⟶ sp R :=
  Spec.map (CommRingCat.ofHom h)

attribute [local instance] MvPolynomial.gradedAlgebra

/-- 到 Y 上某个有限维射影空间的闭浸入。 -/
def Projective (π : X ⟶ Y) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (g : X ⟶ Proj (MvPolynomial.homogeneousSubmodule ι ℤ)),
    IsClosedImmersion (prod.lift π g)

/-! ### 线丛 -/

/-- 在每一点附近都与结构层同构。 -/
def IsLine (L : X.Modules) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Nonempty (SheafOfModules.over L U ≅ SheafOfModules.unit _)

abbrev O (x : X) := (X.presheaf.stalk x : Type)
abbrev stalk (L : X.Modules) (x : X) := (L.presheaf.stalk x : Type)
abbrev germ (L : X.Modules) {U : X.Opens} (s : Γ(L, U)) (x : X) (hx : x ∈ U) : stalk L x :=
  L.presheaf.germ U x hx s

abbrev presheaf (L : X.Modules) :
    PresheafOfModules.{0} (X.presheaf ⋙ forget₂ _ RingCat) := L.val

scoped instance (L : X.Modules) (x : X) : Module (O x) (stalk L x) :=
  inferInstanceAs (Module (X.presheaf.stalk x) ↑(TopCat.Presheaf.stalk (presheaf L).presheaf x))

def Generates (L : X.Modules) {U : X.Opens} (s : Γ(L, U)) (x : X) (hx : x ∈ U) : Prop :=
  Submodule.span (O x) {germ L s x hx} = ⊤

abbrev pb (f : Y ⟶ X) (L : X.Modules) := (Scheme.Modules.pullback f).obj L

open MonoidalCategory in
def tensor (L M : X.Modules) : X.Modules :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj (presheaf L ⊗ presheaf M :)

def tensorPow (L : X.Modules) (n : ℕ) : X.Modules :=
  (fun M => tensor M L)^[n] (.unit X.ringCatSheaf)

abbrev globals (π : X ⟶ sp k) (L : X.Modules) : Module k Γ(L, ⊤) :=
  Module.compHom _ (π.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom)

def dimensionOfSections (π : X ⟶ sp k) (L : X.Modules) :=
  letI := globals π L
  Module.finrank k Γ(L, ⊤)

def Big (π : X ⟶ sp k) (L : X.Modules) : Prop :=
  ∃ d : ℕ, topologicalKrullDim X = d ∧
    ∃ C : ℕ, ∃ᶠ n in atTop, n ^ d ≤ C * dimensionOfSections π (tensorPow L n)

/-! ### 除子与典范线丛 -/

attribute [local instance high] ConditionallyCompletePartialOrderSup.toSupSet in
def idealAt (I : X.IdealSheafData) (x : X) : Ideal (O x) :=
  ⨆ (U : X.affineOpens) (hx : x ∈ U.1), (I.ideal U).map (X.presheaf.germ U x hx).hom

/-- 一组正则参数中若干个互异成员的乘积。 -/
def Crossing {R : Type} [CommRing R] [IsLocalRing R] (I : Ideal R) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (z : ι → R),
    Function.Injective z ∧
    IsLocalRing.maximalIdeal R = Ideal.span (Set.range z) ∧
    ringKrullDim R = (Nat.card ι : WithBot ℕ∞) ∧
    ∃ (n : ℕ) (i : Fin n → ι), Function.Injective i ∧ I = Ideal.span {∏ j, z (i j)}

/-- 配有一个截出 D 的截面的线丛。 -/
def LineOf (D : X.IdealSheafData) (L : X.Modules) : Prop :=
  IsLine L ∧ ∃ s : Γ(L, ⊤), ∀ x, ∃ e : stalk L x ≃ₗ[O x] O x,
    let a := e (germ L s x trivial)
    idealAt D x = Ideal.span {a} ∧ a ∈ (O x)⁰

/-- 这些局部截面的芽在每个茎中都构成一组含 n 个元素的基。 -/
def IsLocallyFreeOfRank (M : X.Modules) (n : ℕ) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ ∃ s : Fin n → Γ(M, U),
    ∀ y (hy : y ∈ U), ∃ b : Module.Basis (Fin n) (O y) (stalk M y),
      ∀ i, b i = M.presheaf.germ U y hy (s i)

/-- 模层之间的交错映射。 -/
structure Alt (M P : X.Modules) (n : ℕ) where
  app (U : X.Opens) : Γ(M, U) [⋀^Fin n]→ₗ[Γ(X, U)] Γ(P, U)
  natural {U V : X.Opens} (i : V ⟶ U) (v : Fin n → Γ(M, U)) :
    P.presheaf.map i.op (app U v) =
      app V (fun j => M.presheaf.map i.op (v j))

/-- 由泛性质刻画 P 是外幂层这一条件。 -/
def IsExteriorPower (M P : X.Modules) (n : ℕ) : Prop :=
  ∃ a : Alt M P n, ∀ (N : X.Modules) (b : Alt M N n),
    ∃! h : P ⟶ N, ∀ U v, h.app U (a.app U v) = b.app U v

/-- 通过泛性质刻画 Kähler 微分层
（使用 Mathlib 中取值于模层的导子）。 -/
def IsKaehlerDifferentialSheaf {S : Scheme.{0}} (f : X ⟶ S) (M : X.Modules) : Prop :=
  ∃ d : PresheafOfModulesOfCommRing.Derivation (F := TopologicalSpace.Opens.map f.base) M.val f.c,
    ∀ N : X.Modules, Function.Bijective (fun h : M ⟶ N => d.postcomp h.val)

abbrev supp {R : Type} [CommRing R] [IsLocalRing R] (x : sp R ⟶ X) : X :=
  x (IsLocalRing.closedPoint R)

abbrev Pt (π : X ⟶ sp k) (F : Type) [Field F] [Algebra k F] :=
  {x : sp F ⟶ X // x ≫ π = spMap (algebraMap k F)}
abbrev AlgPt (π : X ⟶ sp k) := Pt π (AlgebraicClosure k)

section Arithmetic
variable [NumberField k] {π : X ⟶ sp k} {L : X.Modules}

/-- 给出 F=k(x) 及其上的点。 -/
structure FieldOfDefinition (x : AlgPt π) where
  F : IntermediateField k (AlgebraicClosure k)
  num : NumberField F
  finite : Module.Finite k F
  desc : Pt π F
  extends_eq : spMap F.val.toRingHom ≫ desc.val = x.val
  minimal (E : IntermediateField k (AlgebraicClosure k)) (y : Pt π E) :
    spMap E.val.toRingHom ≫ y.val = x.val → F ≤ E

def normalizedLogDiscriminant (F : Type) [Field F] [NumberField F] : ℝ :=
  Real.log |NumberField.discr F| / Module.finrank ℚ F

end Arithmetic

end OAI.NumberTheory.Vojta

namespace OAI.NumberTheory.Vojta.FixedRank

open CategoryTheory AlgebraicGeometry NumberField
open scoped Classical

variable {X Y : Scheme.{0}} {k : Type} [Field k]

/-- 典范丛，所取外幂的次数由 Krull 维数确定。 -/
def Canonical (π : X ⟶ sp k) (K : X.Modules) : Prop :=
  IsLine K ∧ ∃ (n : ℕ) (M : X.Modules), topologicalKrullDim X = n ∧
    IsKaehlerDifferentialSheaf π M ∧ IsLocallyFreeOfRank M n ∧ IsExteriorPower M K n

def IsLogCanonicalBundle (π : X ⟶ sp k) (D : X.IdealSheafData) (L : X.Modules) : Prop :=
  ∃ K B, Canonical π K ∧ LineOf D B ∧ Nonempty (L ≅ tensor K B)

def logCanonicalBundle (π : X ⟶ sp k) (D : X.IdealSheafData) : X.Modules :=
  letI : Nonempty X.Modules := ⟨.unit X.ringCatSheaf⟩
  Classical.epsilon (IsLogCanonicalBundle π D)

variable {R : Type} [CommRing R] {L : X.Modules}

/-- 截面的拉回。 -/
def pull {U : X.Opens} (f : Y ⟶ X) (s : Γ(L, U)) : Γ(pb f L, f ⁻¹ᵁ U) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app L).app U s

abbrev Fibre (L : X.Modules) (x : sp R ⟶ X) := (Γ(pb x L, ⊤) : Type)

-- 为与 Mathlib 的标量约定一致，计入恒等态射诱导的映射（参见 Modules.Tilde）。
scoped instance fibreModule (L : X.Modules) (x : sp R ⟶ X) : Module R (Fibre L x) :=
  Module.compHom _ ((Scheme.ΓSpecIso (.of R)).inv ≫
    (sp R).presheaf.map (𝟙 ⊤).op).hom

/-- 截面的值。 -/
def value {U : X.Opens} (s : Γ(L, U)) (x : sp R ⟶ X) (h : ⊤ ≤ x ⁻¹ᵁ U) : Fibre L x :=
  (pb x L).presheaf.map (homOfLE h).op (pull x s)

end OAI.NumberTheory.Vojta.FixedRank

namespace OAI.NumberTheory.Vojta.Geometry

open CategoryTheory Limits AlgebraicGeometry NumberField
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
variable {X : Scheme.{0}}

abbrev countingBase (S : Finset (FinPlace K)) := Set.integer (S : Set (FinPlace K)) K

/-- 定义计数函数所用的任意固有模型的数据。
不作平坦性假设。 -/
structure ReductionModel (π : X ⟶ Sp K) where
  S : Finset (FinPlace K)
  Y : Scheme.{0}
  model : Y ⟶ Sp (countingBase S)
  proper : IsProper model
  j : X ⟶ Y
  pb : IsPullback j π model (Sp.map (countingBase S).val.toRingHom)

end OAI.NumberTheory.Vojta.Geometry

/-! ## 有限编码及其解释 -/

namespace OAI.NumberTheory.Transcendence.Effective

open scoped Classical

/-- 分子与分母。分母为零时取值为零。 -/
abbrev RatCode := ℤ × ℕ

def decodeRat (z : RatCode) : ℚ := z.1 / (z.2 : ℚ)

open Polynomial in
def decodeCoeff (l : List RatCode) : Polynomial ℚ :=
  l.foldr (fun z p => C (decodeRat z) + X * p) 0

/-- 各项之和。每项给出一个变量指标列表（用重复指标表示幂）
和一个系数编码。若某指标越界，则相应变量取值为零
（即该项不再有贡献）。 -/
abbrev PolyCode (α : Type) := List (List ℕ × α)

open MvPolynomial in
def decodePoly {α : Type} {R : Type*} [CommSemiring R] (dec : α → R) (n : ℕ)
    (l : PolyCode α) : MvPolynomial (Fin n) R :=
  (l.map fun p => C (dec p.2) *
    (p.1.map fun i => if h : i < n then X (⟨i, h⟩ : Fin n) else 0).prod).sum

end OAI.NumberTheory.Transcendence.Effective

namespace OAI.NumberTheory.EffectiveVojta

variable {K F : Type} [Field K] [Field F]

/-- 分子与分母。分母为零时取值为零。 -/
abbrev RatCode := ℤ × ℕ

def RatCode.val (q : RatCode) : ℚ :=
  OAI.NumberTheory.Transcendence.Effective.decodeRat q

/-- 按次数递增排列的有理系数。 -/
abbrev Coeff := List RatCode

def Coeff.val (q : Coeff) : Polynomial ℚ :=
  OAI.NumberTheory.Transcendence.Effective.decodeCoeff q

/-- 按多项式求值（预定在所选本原元的像处求值）。 -/
def Coeff.eval (q : Coeff) (β : F) : F :=
  q.foldr (fun r y => r.1 / (r.2 : F) + β * y) 0

def Coeff.Represents (q : Coeff) [CharZero K] (α : K) : Prop :=
  q.val = minpoly ℚ α ∧ IntermediateField.adjoin ℚ {α} = ⊤

/-- 每项先列出从零开始编号的变量指标，随后给出系数。
重复的指标表示幂。缺失的变量取值为零。 -/
abbrev Poly := List (List ℕ × Coeff)

def Poly.val (p : Poly) (α : K) (n : ℕ) : MvPolynomial (Fin n) K :=
  OAI.NumberTheory.Transcendence.Effective.decodePoly (Coeff.eval · α) n p

def Poly.eval (p : Poly) (β : F) (xs : List F) : F :=
  (p.map fun z => z.2.eval β * (z.1.map (fun i => xs[i]?.getD 0)).prod).sum

/-- 每个子句给出辅助变量的个数、方程、非零条件以及
输出多项式。辅助变量排在输入变量之后。 -/
abbrev Clause := ℕ × List Poly × List Poly × List Poly

def Clause.eval (c : Clause) (β : F) (xs : List F) : Set (List F) :=
  {zs | ∃ ys : List F, ys.length = c.1 ∧
    (∀ p ∈ c.2.1, p.eval β (xs ++ ys) = 0) ∧
    (∀ p ∈ c.2.2.1, p.eval β (xs ++ ys) ≠ 0) ∧
    zs = c.2.2.2.map (Poly.eval · β (xs ++ ys))}

/-- 有限个子句所确定的集合之并。 -/
abbrev Recipe := List Clause

def Recipe.eval (r : Recipe) (β : F) (xs : List F) : Set (List F) :=
  {zs | ∃ c ∈ r, zs ∈ c.eval β xs}

end OAI.NumberTheory.EffectiveVojta

namespace OAI.NumberTheory.EffectiveVojta

open AlgebraicGeometry CategoryTheory

variable {X : Scheme.{0}} {R : Type} [CommRing R]

/-- 带坐标的仿射开片。 -/
structure Patch (π : X ⟶ Sp R) where
  U : X.Opens
  aff : IsAffineOpen U
  n : ℕ
  z : Fin n → X.Raw
  reg (i : Fin n) : X.RegOn U (z i)
  gen : AChart.Gen π z U

namespace Patch
variable {π : X ⟶ Sp R} (P : Patch π)

abbrev chart : AChart π where
  U := P.U
  aff := P.aff
  I := Fin P.n
  z := P.z
  reg := P.reg
  gen := P.gen

abbrev eval : MvPolynomial (Fin P.n) R →+* X.Raw := P.chart.eval

variable {A : Type} [CommRing A] [IsLocalRing A]

abbrev ev (x : X.pt A) : Fin P.n → A := P.chart.ev x

/-- 支点在该开片中的点的通常坐标。 -/
def coord (x : X.pt A) : List A := List.ofFn (P.ev x)

end Patch

variable {K : Type} [Field K] {π : X ⟶ Sp K}

/-- 开片的变量个数和方程。 -/
abbrev EqPatch := ℕ × List Poly

/-- 判定坐标元组是否为解的谓词。 -/
def EqPatch.Holds (q : EqPatch) {F : Type} [Field F] (β : F) (xs : List F) : Prop :=
  xs.length = q.1 ∧ ∀ p ∈ q.2, Poly.eval p β xs = 0

attribute [local instance high] Field.instIsLocalRing in

/-- 在每个扩域上，解恰好是这个开片中
各点的坐标元组。 -/
def EqPatch.Encodes (q : EqPatch) (α : K) (P : Patch π) : Prop :=
  q.1 = P.n ∧ ∀ {F : Type} [Field F] [Algebra K F] (xs : List F),
    q.Holds (algebraMap K F α) xs ↔
    ∃ x : X.pt F, π.pt x = Sp.pt (algebraMap K F) ∧ x.support ∈ P.U ∧ P.coord x = xs

/-- 输出的例外集的补集（即在开片中唯一的输出方程不成立，
也就是指定多项式不为零的地方）。 -/
def Patch.outside (P : Patch π) (α : K) (p : Poly) : X.Opens :=
  P.U ⊓ X.unitOpen (P.eval (p.val α P.n))

end OAI.NumberTheory.EffectiveVojta

/-! ## 截面高度 -/

namespace OAI.NumberTheory.EffectiveVojta

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta

open scoped OAI.NumberTheory.Vojta.FixedRank

/-- 配有有限个整体截面作为生成元的线丛。在每一点处，至少有一个截面的芽
生成该处的茎，等价地，所有这些芽共同生成该茎
（因为此茎是局部环上的秩一自由模）。 -/
structure Generator (Y : Scheme.{0}) where
  L : Y.Modules
  line : IsLine L
  n : ℕ
  s : Fin n → Γ(L, ⊤)
  gen (y : Y) : ∃ i, Generates L (s i) y trivial

variable {Y : Scheme.{0}}

/-- 把线丛表示为两个由整体截面生成的线丛
之差 pos - neg（采用加法记号）。 -/
structure Presentation (L : Y.Modules) where
  pos : Generator Y
  neg : Generator Y
  presents : Nonempty (tensor L neg.L ≅ pos.L)

section
variable (G : Generator Y) {R : Type} [CommRing R] (y : Y.pt R)

/-- 各生成截面的值在给定纤维基下的坐标。 -/
def Generator.values (e : FixedRank.Fibre G.L y.hom ≃ₗ[R] R) : Fin G.n → R :=
  fun i => e (FixedRank.value (G.s i) y.hom le_rfl)

/-- 允许的坐标列表。 -/
def Generator.valueLists : Set (List R) :=
  {vs | ∃ e, vs = List.ofFn (G.values y e)}

end

variable {F : Type} [Field F] [CharZero F]

/-- 一列代数数的绝对对数射影高度。 -/
def coordHeight (vs : List F) : ℝ :=
  OAI.NumberTheory.Transcendence.Arith.projectiveHeight vs.get

attribute [local instance high] EuclideanDomain.toNontrivial in
/-- 选定一组坐标后得到的绝对对数射影高度。
仅用于 ℚ 的代数扩域。 -/
def Generator.height (G : Generator Y) (y : Y.pt F) : ℝ :=
  coordHeight (Classical.epsilon (· ∈ G.valueLists y))

/-- 由该表示确定的高度，适用于 ℚ 的代数扩域。 -/
def Presentation.height {L : Y.Modules} (P : Presentation L) (y : Y.pt F) : ℝ :=
  P.pos.height y - P.neg.height y

end OAI.NumberTheory.EffectiveVojta

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

namespace OAI.NumberTheory.EffectiveVojta

open AlgebraicGeometry CategoryTheory

/-- 输入中一个开片上的高度编码。 -/
abbrev HeightCode := Recipe × Recipe

variable {X Y : Scheme.{0}} {K : Type} [Field K] {π : X ⟶ Sp K}

attribute [local instance 1500] Field.instIsLocalRing Semifield.toCommSemiring in
attribute [local instance 2000] ValuationRing.isLocalRing in
/-- 计算规则在 X 的一个开片上的几何意义。 -/
def Generator.Realizes (G : Generator Y)
    (f : Y ⟶ X) (a : Patch π) (α : K) (r : Recipe) : Prop :=
  ∀ {F : Type} [Field F] [Algebra K F] (y : Y.pt F),
    π.pt (f.pt y) = Sp.pt (algebraMap K F) → (f.pt y).support ∈ a.U →
      let vs := r.eval (algebraMap K F α) (a.coord (f.pt y))
      vs.Nonempty ∧ vs ⊆ G.valueLists y

/-- 高度表示数据的几何意义。 -/
def Presentation.Realizes {L : Y.Modules} (P : Presentation L)
    (f : Y ⟶ X) (a : Patch π) (α : K) (c : HeightCode) : Prop :=
  P.pos.Realizes f a α c.1 ∧ P.neg.Realizes f a α c.2

end OAI.NumberTheory.EffectiveVojta

/-! ## 有限位处的截断计数 -/

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

namespace OAI.NumberTheory.EffectiveVojta

open AlgebraicGeometry CategoryTheory Limits
open OAI.NumberTheory.Transcendence.Arith

variable {K : Type} [Field K] {X : Scheme.{0}}

/-- 到 `K` 上射影空间的一个指定嵌入，
变量从 0 编号至 `n-1`。所用的 ℤ 上的
`PSpace` 和乘积约定都与
`OAI.NumberTheory.Vojta.Projective` 一致。
-/
structure ProjectiveEmbedding (π : X ⟶ Sp K) where
  ι : Type
  n : ℕ
  index : Fin n ≃ ι
  j : X ⟶ PSpace ι
  closed : IsClosedImmersion (prod.lift π j)

namespace HomogContact

variable {F : Type} [Field F] {ι : Type}

section

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

/-- 局部本原向量。 -/
def Primitive (v : Valuation F Γ) (u : ι → F) : Prop :=
  (∀ i, v (u i) ≤ 1) ∧ ∃ i, v (u i) = 1

/-- 将 `p` 映到 `F` 后再乘以 `a`，使其成为局部本原方程。 -/
def PrimitiveScale (v : Valuation F Γ) (r : K →+* F)
    (p : MvPolynomial ι K) (a : F) : Prop :=
  Primitive v (fun m => a * r (p.coeff m))

end

end HomogContact

end OAI.NumberTheory.EffectiveVojta

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

namespace OAI.NumberTheory.EffectiveVojta

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence.Arith

variable {k : Type} [Field k] [NumberField k] {X : Scheme.{0}}
  {π : X ⟶ Sp k} {D : Set X}

/-- 用于判定接触的有限数据。 -/
abbrev ContactCode := List Coeff × Bool × List (Recipe × List Poly)

namespace ContactCode

def guards (C : ContactCode) : List Coeff := C.1
def projective (C : ContactCode) : Bool := C.2.1
def charts (C : ContactCode) : List (Recipe × List Poly) := C.2.2

end ContactCode

/-- 带有闭目标集的模型。
继承由被排除的有限位组成的有限集 `S`。 -/
structure ModelContact (π : X ⟶ Sp k) (D : Set X)
    extends OAI.NumberTheory.Vojta.Geometry.ReductionModel π where
  target : Set Y
  closed : IsClosed target
  preimage : j ⁻¹' target = D

namespace ModelContact

/-- 未被排除的位处的接触。用赋值子环（在 w 处的局部化）
判定提升是否存在。 -/
def hit (m : ModelContact π D)
    {F : Type} [Field F] [NumberField F] (x : X.pt F) (w : FinPlace F) : Prop :=
  w.comap (π.pt x).toRingHom ∉ m.S ∧
  ∃ y : m.Y.pt (w.valuation F).valuationSubring,
    y.map (w.valuation F).valuationSubring.subtype = m.j.pt x ∧ y.support ∈ m.target

/-- 用坐标图的坐标表示的、以模型的基环为系数环的一列多项式，
在该图上截出目标的支集。（`b` 在 `y` 处消失当且仅当
它在该处的芽不是单位。） -/
def Equations (m : ModelContact π D) (q : Patch m.model)
    (B : List (MvPolynomial (Fin q.n) (OAI.NumberTheory.Vojta.Geometry.countingBase m.S))) : Prop :=
  ∀ y ∈ q.U, (y ∈ m.target ↔ ∀ b ∈ B, ¬ IsUnit (q.eval b y))

attribute [local instance 1500] Field.instIsLocalRing Semifield.toCommSemiring in
attribute [local instance 2000] ValuationRing.isLocalRing in
/-- 这条计算规则在域值点上精确描述了从 `p` 到模型坐标图 `q` 的
泛纤维的映射的图像。 -/
def Graph (m : ModelContact π D) (α : k) (p : Patch π) (q : Patch m.model)
    (r : Recipe) : Prop :=
  ∀ {F : Type} [Field F] (x : X.pt F), x.support ∈ p.U →
    ∀ ys : List F,
      (ys ∈ r.eval ((π.pt x).toRingHom α) (p.coord x) ↔
        (m.j.pt x).support ∈ q.U ∧ ys = q.coord (m.j.pt x))

/-- 一个数据片段表示模型的一张坐标图上的映射图像和方程。 -/
def ChartAt (m : ModelContact π D) (α : k) (p : Patch π) (q : Patch m.model)
    (piece : Recipe × List Poly) : Prop :=
  m.Graph α p q piece.1 ∧
  ∃ B, m.Equations q B ∧
    piece.2.map (fun b => b.val α q.n) =
    B.map (MvPolynomial.map (OAI.NumberTheory.Vojta.Geometry.countingBase m.S).val.toRingHom)

end ModelContact

end OAI.NumberTheory.EffectiveVojta

namespace OAI.NumberTheory.EffectiveVojta

/-- 开片依次记录对数典范丛的高度、大线丛的高度
以及截断计数。 -/
abbrev Packet := HeightCode × HeightCode × ContactCode

/-- 输入给出一个本原元的极小多项式、各开片的方程及其
相关数据组成的列表、次数上界和容差。输入和输出中的
域系数都相对于这个本原元表示。 -/
abbrev Input := (Coeff × List (EqPatch × Packet)) × (ℕ × RatCode)

/-- 描述例外集的输出，包括开片指标（从零开始）和开片上的多项式。
开片之外的所有点都列入例外集。 -/
abbrev Cut := ℕ × Poly

end OAI.NumberTheory.EffectiveVojta

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

namespace OAI.NumberTheory.EffectiveVojta

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence.Arith

variable {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ Sp K} {D : Set X}

namespace ProjectiveEmbedding

variable (e : ProjectiveEmbedding π)

/-- 通过标准基本开集和坐标比给出齐次坐标。 -/
def HasCoordinates {R : Type} [CommRing R] (x : X.pt R) (u : Fin e.n → R) : Prop :=
  PSpace.HasCoordinates (e.j.pt x) (u ∘ e.index.symm)

/-- 这些方程均为齐次方程，并在 `X` 中按**集合**意义截出 `D`。
在域值点上检验（等价地，可在剩余域上检验），
并用结构同态对系数求值。 -/
def CutsOut (D : Set X) (B : List (MvPolynomial (Fin e.n) K)) : Prop :=
  (∀ p ∈ B, ∃ d, p.IsHomogeneous d) ∧
    ∀ {F : Type} [Field F] (x : X.pt F) (u : Fin e.n → F), e.HasCoordinates x u →
      (x.support ∈ D ↔ ∀ p ∈ B, p.eval₂ (π.pt x).toRingHom u = 0)

/-- 在每个开片上用坐标规则给出判定接触所用的嵌入，
即给出一条返回坐标代表元的计算规则。可以采用覆盖该开片的
任意通常的局部公式，例如在主开集上给出的一组多项式。
在域值点上检验。 -/
def HasCode (α : K) (P : Patch π) (r : Recipe) : Prop :=
  ∀ {F : Type} [Field F] (x : X.pt F), x.support ∈ P.U →
    let outputs := r.eval ((π.pt x).toRingHom α) (P.coord x)
    outputs.Nonempty ∧ ∀ ys ∈ outputs, ∃ u, e.HasCoordinates x u ∧ List.ofFn u = ys

end ProjectiveEmbedding

variable [NumberField K]

/-- 对每个被排除的位，都有一个非零的判别元在该位处不是局部单位。 -/
def ContactCode.Excludes (C : ContactCode) (α : K) (S : Finset (FinPlace K)) : Prop :=
  ∀ v ∈ S, ∃ g ∈ C.guards, g.eval α ≠ 0 ∧ v.valuation K (g.eval α) ≠ 1

/-- 各坐标图覆盖整个模型，所给方程在每张图上刻画目标集。 -/
def ModelContact.HasCode (m : ModelContact π D) (α : K) (p : Patch π)
    (C : ContactCode) : Prop :=
  C.projective = false ∧ C.Excludes α m.S ∧
    (∀ piece ∈ C.charts, ∃ q, m.ChartAt α p q piece) ∧
    ∀ y : m.Y, ∃ piece ∈ C.charts, ∃ q, m.ChartAt α p q piece ∧ y ∈ q.U

namespace Solvers

/-- 齐次检验所用的几何输入。 -/
structure Homogeneous (π : X ⟶ Sp K) (D : Set X) where
  S : Finset (FinPlace K)
  embedding : ProjectiveEmbedding π
  equations : List (MvPolynomial (Fin embedding.n) K)
  cuts : embedding.CutsOut D equations

/-- 编码记录被排除的各个位所对应的判别元、坐标规则
以及方程。 -/
def Homogeneous.HasCode (c : Homogeneous π D)
    (α : K) (P : Patch π) (C : ContactCode) : Prop :=
  C.Excludes α c.S ∧ C.projective = true ∧
  ∃ (r : Recipe) (B : List Poly),
    C.charts = [(r, B)] ∧
    c.embedding.HasCode α P r ∧
    B.map (fun p => p.val α c.embedding.n) = c.equations

variable {F : Type} [Field F] [NumberField F]

open HomogContact (Primitive PrimitiveScale)

/-- 在未被排除的位处，每个非零方程在约化后都在该点消失。
点的坐标组和各个方程分别作数乘，使它们各自本原。 -/
def Homogeneous.hit (c : Homogeneous π D) (x : X.pt F) (w : FinPlace F) : Prop :=
  let r := (π.pt x).toRingHom
  let v := w.valuation F
  w.comap r ∉ c.S ∧ ∃ u, c.embedding.HasCoordinates x u ∧ Primitive v u ∧
    ∀ p ∈ c.equations, p ≠ 0 → ∃ a, PrimitiveScale v r p a ∧ v (a * p.eval₂ r u) < 1

/-- 接触条件的规定。 -/
def Contact (π : X ⟶ Sp K) (D : Set X) :=
  ModelContact π D ⊕ Homogeneous π D

namespace Contact

/-- 用给定的本原元 α 和开片 p 表示接触条件。 -/
def Presented (t : Contact π D) (α : K) (p : Patch π) (C : ContactCode) : Prop :=
  Sum.elim (fun m => m.HasCode α p C) (fun m => m.HasCode α p C) t

/-- 被排除的位以外的接触。结构映射确定基域的嵌入。 -/
def hit (t : Contact π D) (x : X.pt F) (w : FinPlace F) : Prop :=
  Sum.elim (fun m => m.hit x w) (fun m => m.hit x w) t

open scoped Classical in
/-- 经绝对归一化的截断计数函数。
每个位至多计入一次，权重为
log #κ(w) / [F:ℚ]。 -/
def count (t : Contact π D) (x : X.pt F) : ℝ :=
  (∑ᶠ w : FinPlace F, if t.hit x w then Real.log w.asIdeal.absNorm else 0) /
    Module.finrank ℚ F

end Contact

end Solvers
end OAI.NumberTheory.EffectiveVojta

namespace OAI.NumberTheory.EffectiveVojta.Solvers

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta

/-- 输入所表示的数学问题。`X` 为簇，`f : Y ⟶ X` 为射影改型，
`D` 为除子。在同构成立的区域内，选取 `X` 的一个或多个
仿射开片，其中至少有一个非空。
（在纯射影情形下，取 `f` 为恒等态射，并可取
`X` 的任一有限仿射开覆盖。） -/
structure Problem where
  K : Type
  [field : Field K]
  [nf : NumberField K]
  X : Scheme.{0}
  π : X ⟶ sp K
  proper : IsProper π
  smooth : Smooth π
  integral : IsIntegral X

  D : X.IdealSheafData
  /-- 除子在 étale 局部具有正规交叉。 -/
  nc : ∀ x, ∃ (U : Scheme.{0}) (p : U ⟶ X), Etale p ∧
    ∃ y, p y = x ∧ Crossing (idealAt (D.comap p) y)
  err : X.Modules
  line : IsLine err
  big : Big π err

  Y : Scheme.{0}
  f : Y ⟶ X
  integralY : IsIntegral Y
  projective : OAI.NumberTheory.Vojta.Projective (f ≫ π)

  patches : List (Patch π)
  iso_over : ∀ p ∈ patches, IsIso (f ∣_ p.U)
  nonempty : ∃ p ∈ patches, (p.U : Set X).Nonempty

  hKD : Presentation (pb f (FixedRank.logCanonicalBundle π D))
  hA : Presentation (pb f err)
  contact : Contact π D.support

  b : ℕ
  ε : ℚ
  degree_pos : 1 ≤ b
  eps_pos : 0 < ε

attribute [instance] Problem.field Problem.nf

/-- 两份开片列表长度相同，并在每个指标处相符。
所有编码都使用本原元 α。 -/
def Problem.Encoded (P : Problem) (α : P.K) (u : Input) : Prop :=
  u.1.1.Represents α ∧
  u.2.1 = P.b ∧
  u.2.2.val = P.ε ∧
  List.Forall₂ (fun patch (item : EqPatch × Packet) =>
    item.1.Encodes α patch ∧
    P.hKD.Realizes P.f patch α item.2.1 ∧
    P.hA.Realizes P.f patch α item.2.2.1 ∧
    P.contact.Presented α patch item.2.2.2) P.patches u.1.2

/-- 例外集包含该开片的补集以及所给方程
在该开片中的零点集。 -/
def Problem.exception (P : Problem) (α : P.K) (patch : Patch P.π) (p : Poly) : Set P.X :=
  (patch.outside α p : Set P.X)ᶜ

attribute [local instance] FieldOfDefinition.num

/-- 对每个符合条件的点，在它的唯一提升处计算截面高度，
在它的定义域中计算截断计数和判别式。 -/
def Problem.Correct (P : Problem) (Z : Set P.X) (C : ℤ) : Prop :=
  ∀ (x : AlgPt P.π), supp x.val ∉ Z → supp x.val ∉ P.D.support →
  ∀ (F : FieldOfDefinition x), Module.finrank P.K F.F ≤ P.b →
    (∃! y : P.Y.pt (AlgebraicClosure P.K), y.hom ≫ P.f = x.val) ∧
    ∀ y : P.Y.pt (AlgebraicClosure P.K), y.hom ≫ P.f = x.val →
      P.hKD.height y ≤
        P.contact.count ⟨F.desc.val⟩ + normalizedLogDiscriminant F.F + (P.ε : ℝ) * P.hA.height y + C

/-- 所给截取数据有效（开片指标对应于实际开片，例外集为真闭集），
且对于给定的整数，所要求的不等式成立。 -/
def Problem.Solved (P : Problem) (α : P.K) (e : Cut) (C : ℤ) : Prop :=
  ∃ p : Patch P.π, P.patches[e.1]? = some p ∧
    let Z := P.exception α p e.2
    IsClosed Z ∧ Z ≠ Set.univ ∧ P.Correct Z C

end OAI.NumberTheory.EffectiveVojta.Solvers

/-! ## 编码的覆盖性与统一求解算法 -/

namespace OAI.NumberTheory.EffectiveVojta.Solvers

/-- 每个几何问题都可以用有限编码表示。 -/
theorem coverage (P : Problem) : ∃ α u, P.Encoded α u := by
  sorry

-- Input 上的标准 Primcodable 实例较大（积与列表相互嵌套）。
set_option synthInstance.maxSize 1000

/-- 计算一个真例外集和一个正整数常数。 -/
theorem solve_correct :
  ∃ f : Input →. Cut × ℤ, Partrec f ∧
    ∀ u (P : Problem) (α : P.K), P.Encoded α u →
      ∃ e C, (e, C) ∈ f u ∧ 0 < C ∧ P.Solved α e C := by
  sorry

/-- 在正维情形下，对任意给定的整数常数计算一个真例外集。 -/
theorem prescribed_correct :
  ∃ f : Input × ℤ →. Cut, Partrec f ∧
    ∀ u (P : Problem) (α : P.K), P.Encoded α u →
      0 < topologicalKrullDim P.X →
      ∀ C : ℤ, ∃ e ∈ f (u, C), P.Solved α e C := by
  sorry

end OAI.NumberTheory.EffectiveVojta.Solvers
