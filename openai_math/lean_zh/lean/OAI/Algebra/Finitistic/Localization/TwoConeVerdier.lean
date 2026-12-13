import Mathlib.CategoryTheory.Triangulated.Generators
import Mathlib.CategoryTheory.Localization.Linear
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
noncomputable section
open CategoryTheory Limits Pretriangulated Category
namespace LittleFinitistic.TwoConeVerdier

variable {C : Type*} [Category* C] [HasZeroObject C] [Preadditive C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]

/-- 两个指定的锥三角，其首个映射是待求逆的分母。 -/
structure ConePair (C : Type*) [Category* C] [HasShift C ℤ] [Preadditive C]
    [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] where
  first : Triangle C
  second : Triangle C
  first_distinguished : first ∈ distTriang C
  second_distinguished : second ∈ distTriang C

namespace ConePair
variable (T : ConePair C)

/-- 生成元只有这两个锥对象。 -/
def generators : ObjectProperty C := fun X => X = T.first.obj₃ ∨ X = T.second.obj₃
instance : T.generators.Nonempty := ⟨T.first.obj₃, Or.inl rfl⟩

/-- 包含这两个锥的最小厚子范畴。 -/
abbrev S : ObjectProperty C := T.generators.triangEnvelope

/-- 恰为锥属于 S 的那些映射。 -/
abbrev Sigma : MorphismProperty C := T.S.trW

/-- 关于该锥类的 Verdier 局部化。 -/
abbrev Q := T.Sigma.Localization
abbrev q : C ⥤ T.Q := T.Sigma.Q

/-- 这里给出的分式演算已由三角公理推出。 -/
theorem rightFractions [IsTriangulated C] : T.Sigma.HasRightCalculusOfFractions := inferInstance

theorem quotient_triangulated [IsTriangulated C] : IsTriangulated T.Q := inferInstance

theorem source_localization : T.q.IsLocalization T.Sigma := inferInstance

theorem first_cone_mem : T.S T.first.obj₃ := T.generators.le_triangEnvelope _ (Or.inl rfl)
theorem second_cone_mem : T.S T.second.obj₃ := T.generators.le_triangEnvelope _ (Or.inr rfl)

theorem first_mem : T.Sigma T.first.mor₁ :=
  ObjectProperty.trW.mk _ T.first_distinguished T.first_cone_mem

theorem second_mem : T.Sigma T.second.mor₁ :=
  ObjectProperty.trW.mk _ T.second_distinguished T.second_cone_mem

instance : IsIso (T.q.map T.first.mor₁) := Localization.inverts _ _ _ T.first_mem
instance : IsIso (T.q.map T.second.mor₁) := Localization.inverts _ _ _ T.second_mem

/-- 锥判据与任意选取的可区别锥三角一致。 -/
theorem sigma_iff (U : Triangle C) (hU : U ∈ distTriang C) :
    T.Sigma U.mor₁ ↔ T.S U.obj₃ := T.S.trW_iff_of_distinguished U hU

/-- 精确的最小性，包括对取直和项封闭。 -/
theorem thick_minimal (P : ObjectProperty C) [P.IsTriangulated] [P.IsStableUnderRetracts]
    (h₁ : P T.first.obj₃) (h₂ : P T.second.obj₃) : T.S ≤ P := by
  change T.generators.triangEnvelope ≤ P
  apply (ObjectProperty.triangEnvelope_le_iff T.generators (Q := P)).mpr
  intro X hX
  rcases hX with rfl | rfl <;> assumption

/-- 每个态射都可写成分母位于源端的屋顶图式。 -/
theorem roof [IsTriangulated C] {X Y : C} (f : T.q.obj X ⟶ T.q.obj Y) :
    ∃ (r : T.Sigma.RightFraction X Y), f = r.map T.q (Localization.inverts _ _) :=
  Localization.exists_rightFraction _ _ f

/-- 手稿中的零分式法则，采用实际的分母。 -/
theorem zero_fraction [IsTriangulated C] {X Y : C} (f : X ⟶ Y) (hf : T.q.map f = 0) :
    ∃ (Z : C) (v : Z ⟶ X), T.Sigma v ∧ v ≫ f = 0 := by
  have he : T.q.map f = T.q.map (0 : X ⟶ Y) := by simpa using hf
  obtain ⟨Z,v,hv,h⟩ := (MorphismProperty.map_eq_iff_precomp T.q T.Sigma f 0).mp he
  exact ⟨Z,v,hv,by simpa using h⟩

variable {D : Type*} [Category* D] [HasZeroObject D] [Preadditive D]
  [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

instance zeroRetracts : ObjectProperty.IsStableUnderRetracts (IsZero (C := D)) where
  of_retract r h := by
    rw [IsZero.iff_id_eq_zero, ← r.retract, h.eq_of_tgt r.i 0, zero_comp]

instance zeroShift : ObjectProperty.IsStableUnderShift (IsZero (C := D)) ℤ where
  isStableUnderShiftBy n := { le_shift := fun _ h => (shiftFunctor D n).map_isZero h }

instance zeroTriangulated : ObjectProperty.IsTriangulated (IsZero (C := D)) where
  toIsTriangulatedClosed₂ := .mk' (fun U hU h₁ h₃ => U.isZero₂_of_isZero₁₃ hU h₁ h₃)

variable (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
  [IsIso (F.map T.first.mor₁)] [IsIso (F.map T.second.mor₁)]

instance kernelRetracts : F.kernel.IsStableUnderRetracts where
  of_retract r h := ObjectProperty.IsStableUnderRetracts.of_retract (P := IsZero (C := D)) (r.map F) h

/-- 使所列两个箭头可逆的正合函子把所需的两个生成锥都映为零，
从而把它们的整个厚闭包映为零。 -/
theorem evaluation_kills : T.S ≤ F.kernel := by
  apply T.thick_minimal F.kernel
  · exact (F.mapTriangle.obj T.first).isZero₃_of_isIso₁
      (F.map_distinguished _ T.first_distinguished)
      (inferInstanceAs (IsIso (F.map T.first.mor₁)))
  · exact (F.mapTriangle.obj T.second).isZero₃_of_isIso₁
      (F.map_distinguished _ T.second_distinguished)
      (inferInstanceAs (IsIso (F.map T.second.mor₁)))

theorem evaluation_inverts : T.Sigma.IsInvertedBy F := by
  intro X Y f hf
  obtain ⟨Z,g,h,hU,hZ⟩ := hf
  exact ((F.mapTriangle.obj (Triangle.mk f g h)).isZero₃_iff_isIso₁
    (F.map_distinguished _ hU)).mp (T.evaluation_kills F _ hZ)

/-- 由实际的商范畴出发的诱导函子。 -/
def evaluation : T.Q ⥤ D := Localization.lift F (T.evaluation_inverts F) T.q

def evaluation_fac : T.q ⋙ T.evaluation F ≅ F :=
  Localization.fac F (T.evaluation_inverts F) T.q

end ConePair
end LittleFinitistic.TwoConeVerdier

end

end OAI
