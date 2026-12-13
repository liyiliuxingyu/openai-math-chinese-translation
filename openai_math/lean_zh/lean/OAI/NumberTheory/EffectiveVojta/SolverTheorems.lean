module
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
public import Mathlib
public import OAI.NumberTheory.EffectiveVojta.Problem
import OAI.NumberTheory.EffectiveVojta.Main
import OAI.NumberTheory.Transcendence.Arith.Place.Value

/-!
# 标准射影坐标下的有效 Vojta 求解器

库中把标准开集及截面组织成一个图册。
下面的陈述直接使用分式。我们将两种描述等同起来，
并将编码和不等式转移到原有的求解器上。
-/

@[expose] public section
noncomputable section

open CategoryTheory

attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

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

namespace AlgebraicGeometry.PSpace

variable {ι : Type}

private theorem coordinateRatio_eq (i j : ι) :
    coordinateRatio i j = ⟨chart i, ratio i j⟩ :=
  (eq_of_heq (Sigma.mk.inj (chart_ratio_eq_proj i j)).2).symm

private theorem hasCoordinates_iff {R : Type} [CommRing R] (x : (PSpace ι).pt R) (v : ι → R) :
    HasCoordinates x v ↔ Rep x v := by
  have heq : @coordinateRatio ι = fun i j => ⟨chart i, ratio i j⟩ :=
    funext fun i => funext fun j => coordinateRatio_eq i j
  unfold HasCoordinates
  rw [heq]
  constructor
  · rintro ⟨hu, ht⟩
    refine ⟨hu, ?_⟩
    intro T _ _ f i hi j
    rw [normVec, dite_eq_left hi]
    exact ht f i j hi
  · intro hv
    refine ⟨hv.unimod, ?_⟩
    intro T _ _ f i j _ hi
    have hi' : InChart (x.map f) i := hi
    have h := hv.on_chart f i hi' j
    rwa [normVec, dite_eq_left hi'] at h

end AlgebraicGeometry.PSpace

namespace OAI.NumberTheory.EffectiveVojta.Solvers

open AlgebraicGeometry OAI.NumberTheory.Transcendence.Arith

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
  {X : Scheme.{0}} {π : X ⟶ Sp K} {D : Set X}

omit [NumberField K] [NumberField F] in
private theorem coordinates_iff (e : ProjectiveEmbedding π) (x : X.pt F) (u : Fin e.n → F) :
    e.HasCoordinates x u ↔ e.Rep x u :=
  PSpace.hasCoordinates_iff _ _

private def Homogeneous.original (c : Homogeneous π D) : HomogContact π D where
  S := c.S
  embedding := c.embedding
  equations := c.equations
  cuts := by
    refine ⟨c.cuts.1, ?_⟩
    intro L _ x u hu
    exact c.cuts.2 x u ((coordinates_iff _ _ _).mpr hu)

private def Contact.original (t : Contact π D) : EffectiveVojta.Contact π D :=
  Sum.map id Homogeneous.original t

private theorem excludes_iff (C : ContactCode) (α : K) (S : Finset (FinPlace K)) :
    C.Excludes α S ↔ C.Omits α S := by
  have hu (v : FinPlace K) (x : K) : v.abv x = 1 ↔ v.valuation K x = 1 := by
    simpa using v.abv_eq_step_zpow_iff x 0
  simp only [ContactCode.Excludes, ContactCode.Omits, ne_eq, hu]

private theorem Contact.presented_iff (t : Contact π D) (α : K) (p : Patch π) (C : ContactCode) :
    t.Presented α p C ↔ t.original.Presented α p C := by
  cases t with
  | inl m =>
    change m.HasCode α p C ↔ m.Presented α p C
    rw [ModelContact.HasCode, excludes_iff]
    constructor
    · rintro ⟨hf, ho, hc, hcov⟩
      exact ⟨hf, ho, hc, hcov⟩
    · intro h
      exact ⟨h.flag, h.omits, h.chart, h.cover⟩
  | inr c =>
    change c.HasCode α p C ↔ c.original.Presented α p C
    simp only [Homogeneous.HasCode, HomogContact.Presented, Homogeneous.original,
      ProjectiveEmbedding.HasCode, ProjectiveEmbedding.Presented, coordinates_iff, excludes_iff]

private theorem Contact.hit_iff (t : Contact π D) (x : X.pt F) (w : FinPlace F) :
    t.hit x w ↔ t.original.hit x w := by
  cases t with
  | inl => rfl
  | inr c =>
    change c.hit x w ↔ c.original.hit x w
    simp only [Homogeneous.hit, HomogContact.hit, Homogeneous.original, coordinates_iff]
    rfl

private theorem Contact.count_eq (t : Contact π D) (x : X.pt F) :
    t.count x = t.original.count x := by
  have h : t.hit x = t.original.hit x := funext fun w => propext (t.hit_iff x w)
  unfold count EffectiveVojta.Contact.count
  rw [h]

private def Problem.original (P : Problem) : EffectiveVojta.Problem where
  K := P.K
  X := P.X
  π := P.π
  proper := P.proper
  smooth := P.smooth
  integral := P.integral
  D := P.D
  nc := P.nc
  err := P.err
  line := P.line
  big := P.big
  Y := P.Y
  f := P.f
  integralY := P.integralY
  projective := P.projective
  patches := P.patches
  iso_over := P.iso_over
  nonempty := P.nonempty
  hKD := P.hKD
  hA := P.hA
  contact := P.contact.original
  b := P.b
  ε := P.ε
  degree_pos := P.degree_pos
  eps_pos := P.eps_pos

private theorem Problem.encoded_iff (P : Problem) (α : P.K) (u : Input) :
    P.Encoded α u ↔ P.original.Encoded α u := by
  simp only [Encoded, EffectiveVojta.Problem.Encoded, original, Contact.presented_iff]
  rfl

private theorem Problem.solved_iff (P : Problem) (α : P.K) (e : Cut) (C : ℤ) :
    P.Solved α e C ↔ P.original.Solved α e C := by
  simp only [Solved, EffectiveVojta.Problem.Solved, Correct, EffectiveVojta.Problem.Correct,
    exception, EffectiveVojta.Problem.exception, original, Contact.count_eq]
  rfl

/-- 每个几何问题都可以用有限编码表示。 -/
theorem coverage (P : Problem) : ∃ α u, P.Encoded α u := by
  obtain ⟨α, u, h⟩ := effective_truncated_height_inequality.foundations.coverage P.original
  exact ⟨α, u, (P.encoded_iff α u).mpr h⟩

-- Input 上的标准 Primcodable 实例较大（积与列表相互嵌套）。
set_option synthInstance.maxSize 1000

/-- 计算一个真例外集和一个正整数常数。 -/
theorem solve_correct :
  ∃ f : Input →. Cut × ℤ, Partrec f ∧
    ∀ u (P : Problem) (α : P.K), P.Encoded α u →
      ∃ e C, (e, C) ∈ f u ∧ 0 < C ∧ P.Solved α e C := by
  obtain ⟨f, hf, h⟩ := EffectiveVojta.solve_correct
  refine ⟨f, hf, ?_⟩
  intro u P α hu
  obtain ⟨e, C, he, hC, hs⟩ := h u P.original α ((P.encoded_iff α u).mp hu)
  exact ⟨e, C, he, hC, (P.solved_iff α e C).mpr hs⟩

/-- 在正维情形下，对任意给定的整数常数计算一个真例外集。 -/
theorem prescribed_correct :
  ∃ f : Input × ℤ →. Cut, Partrec f ∧
    ∀ u (P : Problem) (α : P.K), P.Encoded α u →
      0 < topologicalKrullDim P.X →
      ∀ C : ℤ, ∃ e ∈ f (u, C), P.Solved α e C := by
  obtain ⟨f, hf, h⟩ := EffectiveVojta.prescribed_correct
  refine ⟨f, hf, ?_⟩
  intro u P α hu hd C
  obtain ⟨e, he, hs⟩ := h u P.original α ((P.encoded_iff α u).mp hu) hd C
  exact ⟨e, he, (P.solved_iff α e C).mpr hs⟩

end OAI.NumberTheory.EffectiveVojta.Solvers
