import OAI.Algebra.Finitistic.Rectification.InducedDiagram
import OAI.Algebra.Finitistic.Rectification.TotalFunctorial
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
open CategoryTheory CategoryTheory.Limits HomologicalComplex CochainComplex
open LittleFinitistic.RectificationTotal
open scoped TensorProduct ModuleCat.Algebra
noncomputable section
namespace ExternalTensor.Section4.SourceFiltration
universe u
variable {k B : Type u} [Field k] [Ring B] [Algebra k B]
variable {A J R : Type} [Fintype A] [Fintype J] [Fintype R]
variable (t : AssemblyData (C := BiComplex k B) (A := A) (J := J) (R := R))

/-- 源指标至少为一的部分，包含实际的 D1 和 D2 顶点项及 D1 箭头项。 -/
abbrev F1₀ := t.V₁ ⊞ t.V₂
abbrev F1₁ := ⨁ t.V
def Z : BiComplex k B where
  X _ := ModuleCat.of _ PUnit
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

def p1 : F1₁ t ⟶ F1₀ t :=
  biproduct.desc fun b => t.pb₁ b ≫ biprod.inl - t.pb₂ b ≫ biprod.inr

def h1 : Homotopy ((0 : Z ⟶ F1₁ t) ≫ p1 t) 0 where
  hom _ _ := 0
  zero _ _ _ := rfl
  comm _ := by simp [dNext, prevD]

/-- 源指标零对应的商，恰好保留路径乘法项。 -/
def p0 : (⨁ t.U) ⟶ t.V₀ := biproduct.desc t.pa₀

def q0 : t.L₂ ⟶ (⨁ t.U) :=
  biproduct.desc fun r => ∑ a, ∑ b, t.qa r a b ≫ biproduct.ι t.U a

theorem q0_p0 : q0 t ≫ p0 t = 0 := by
  apply biproduct.hom_ext'
  intro r
  simpa [q0, p0, Preadditive.sum_comp] using t.first r

def h0 : Homotopy (q0 t ≫ p0 t) 0 where
  hom _ _ := 0
  zero _ _ _ := rfl
  comm n := by rw [q0_p0]; simp [dNext, prevD]

omit [Fintype R] in
@[reassoc] theorem in_p : (biprod.inr : F1₁ t ⟶ t.L₁) ≫ t.p =
    p1 t ≫ (biprod.inr : F1₀ t ⟶ t.L₀) := by
  apply biproduct.hom_ext'
  intro b
  simp [AssemblyData.p, p1, AssemblyData.in₁, AssemblyData.in₂,
    Preadditive.sub_comp]

omit [Fintype R] in
@[reassoc] theorem p_out : t.p ≫ (biprod.fst : t.L₀ ⟶ t.V₀) =
    (biprod.fst : t.L₁ ⟶ ⨁ t.U) ≫ p0 t := by
  apply biprod.hom_ext' <;> apply biproduct.hom_ext' <;> intro a <;>
    simp [AssemblyData.p, p0, AssemblyData.in₀, AssemblyData.in₁,
      AssemblyData.in₂, Preadditive.sub_comp]

@[reassoc] theorem q_out : t.q ≫ (biprod.fst : t.L₁ ⟶ ⨁ t.U) = q0 t := by
  apply biproduct.hom_ext'
  intro r
  simp [AssemblyData.q, q0, Preadditive.sum_comp, Preadditive.add_comp]

variable (h : Homotopy (t.q ≫ t.p) 0)
/-- 将原来的直和项包含映射表示为保持指定同伦的三元组。 -/
def include1 : MapData (p1 t) 0 (h1 t) t.p t.q h where
  f₀ := biprod.inr
  f₁ := biprod.inr
  f₂ := 0
  commP := in_p t
  commQ := by simp
  commH i j := by simp [h1]

/-- 到实际的源指标零所对应的商的投影。此条件仅记录给定同伦
会增大源指标。下文将对 Section4 的输入证明这一点。 -/
def quotient0 (hh : ∀ i j, h.hom i j ≫ (biprod.fst : t.L₀ ⟶ t.V₀).f j = 0) :
    MapData t.p t.q h (p0 t) (q0 t) (h0 t) where
  f₀ := biprod.fst
  f₁ := biprod.fst
  f₂ := 𝟙 _
  commP := (p_out t).symm
  commQ := by simpa using (q_out t).symm
  commH i j := by simpa [h0] using (hh i j).symm

/-- 滤过的第二步及其源指标一所对应的商。 -/
def p2 : Z (k := k) (B := B) ⟶ t.V₂ := 0

def h2 : Homotopy ((0 : Z ⟶ Z) ≫ p2 t) 0 where
  hom _ _ := 0
  zero _ _ _ := rfl
  comm _ := by simp [p2, dNext, prevD]

def pGrade1 : F1₁ t ⟶ t.V₁ := biproduct.desc t.pb₁

def hGrade1 : Homotopy ((0 : Z ⟶ F1₁ t) ≫ pGrade1 t) 0 where
  hom _ _ := 0
  zero _ _ _ := rfl
  comm _ := by simp [dNext, prevD]

def include2 : MapData (p2 t) 0 (h2 t) (p1 t) 0 (h1 t) where
  f₀ := biprod.inr
  f₁ := 0
  f₂ := 𝟙 _
  commP := by simp [p2]
  commQ := by simp
  commH i j := by simp [h1, h2]

def quotient1 : MapData (p1 t) 0 (h1 t) (pGrade1 t) 0 (hGrade1 t) where
  f₀ := biprod.fst
  f₁ := 𝟙 _
  f₂ := 𝟙 _
  commP := by
    rw [Category.id_comp]
    apply biproduct.hom_ext'
    intro b
    simp [p1, pGrade1, Preadditive.sub_comp]
  commQ := by simp
  commH i j := by simp [h1, hGrade1]

/-- 改变端点所用的证明不影响同伦的各分量。 -/
theorem cast_hom {X Y : BiComplex k B} {a b a' b' : X ⟶ Y}
    (ha : a = a') (hb : b = b') (e : Homotopy a b = Homotopy a' b')
    (v : Homotopy a b) : (cast e v).hom = v.hom := by
  subst a'
  subst b'
  rfl

variable (s : Quadratic k B (A := A) (J := J) (R := R))
variable (D₀ D₁ D₂ : RightComplex B)
variable (f : A → (D₀ ⟶ D₁)) (g : J → (D₁ ⟶ D₂))
variable (H : ∀ r, Homotopy (relationMap s D₀ D₁ D₂ f g r) 0)

theorem induced_h_out (i j : ℤ) :
    (nullHomotopy s D₀ D₁ D₂ f g H).hom i j ≫
      (biprod.fst : L0Prime s D₀ D₁ D₂ f g ⟶
        (inducedData s D₀ D₁ D₂ f g).V₀).f j = 0 := by
  classical
  unfold nullHomotopy
  simp only [eq_mpr_eq_cast, eq_mp_eq_cast]
  rw [cast_hom (by simp [AssemblyData.composite]) (by simp)]
  rw [cast_hom (ha := ?_) (hb := ?_)]
  rotate_left
  · simp
  · simp
  change ((-1 : k) • h s D₀ D₁ D₂ f g H i j) ≫ _ = 0
  rw [Linear.smul_comp]
  suffices h s D₀ D₁ D₂ f g H i j ≫
      (biprod.fst : L0Prime s D₀ D₁ D₂ f g ⟶
        (inducedData s D₀ D₁ D₂ f g).V₀).f j = 0 by rw [this, smul_zero]
  rw [h_formula, Preadditive.sum_comp]
  apply Finset.sum_eq_zero
  intro r _
  dsimp only [AssemblyData.in₂]
  erw [Category.assoc, Category.assoc, ← comp_f, Category.assoc, biprod.inr_fst,
    CategoryTheory.Limits.comp_zero]

/-- 第 4 节中实际的源指标滤过包含映射，未预先假设任何分解。 -/
abbrev inducedInclude1 := include1 (inducedData s D₀ D₁ D₂ f g)
  (nullHomotopy s D₀ D₁ D₂ f g H)
/-- 第 4 节中实际的源指标商，同伦相容性已在上文证明。 -/
abbrev inducedQuotient0 := quotient0 (inducedData s D₀ D₁ D₂ f g)
  (nullHomotopy s D₀ D₁ D₂ f g H) (induced_h_out s D₀ D₁ D₂ f g H)
end ExternalTensor.Section4.SourceFiltration

end

end OAI
