import OAI.Algebra.Finitistic.Localization.ChainRepresentatives
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

namespace LittleFinitistic.RectificationTotal
open CategoryTheory CategoryTheory.Limits HomologicalComplex CochainComplex HomComplex

variable {C : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C]
variable {L₀ L₁ L₂ : CochainComplex C ℤ} (p : L₁ ⟶ L₀) (q : L₂ ⟶ L₁)
  (h : Homotopy (q ≫ p) 0)

/-- 关系的零同伦使 p 得以延拓到第一个映射锥上。 -/
noncomputable def rectifyingMap : mappingCone q ⟶ L₀ :=
  mappingCone.desc q (Cochain.ofHomotopy h) p (by simp [δ_ofHomotopy])

/-- 将三列同伦图表严格化的真正上链复形。
映射锥的约定确定所有微分的符号，下文给出
由三列构成的各项的同构。 -/
noncomputable def total : CochainComplex C ℤ := mappingCone (rectifyingMap p q h)

/-- 总复形恰由这三个有限列组成。 -/
noncomputable def termIso (i : ℤ) :
    (total p q h).X i ≅ (L₂.X (i+2) ⊞ L₁.X (i+1)) ⊞ L₀.X i :=
  homotopyCofiber.XIsoBiprod (rectifyingMap p q h) i (i+1) (by simp) ≪≫
    biprod.mapIso (homotopyCofiber.XIsoBiprod q (i+1) (i+2) (by simp; omega)) (Iso.refl _)

@[simp] theorem total_isZero (i : ℤ) :
    IsZero ((total p q h).X i) ↔
      (IsZero (L₂.X (i+2)) ∧ IsZero (L₁.X (i+1))) ∧ IsZero (L₀.X i) := by
  rw [(termIso p q h i).isZero_iff,biprod_isZero_iff,biprod_isZero_iff]

/-- 各列有界，则实际的总复形也有界。 -/
theorem total_bounded (lo hi : ℤ)
    (h₀ : ∀ i, i < lo ∨ hi < i → IsZero (L₀.X i))
    (h₁ : ∀ i, i < lo ∨ hi < i → IsZero (L₁.X i))
    (h₂ : ∀ i, i < lo ∨ hi < i → IsZero (L₂.X i)) :
    ∀ i, i < lo-2 ∨ hi < i → IsZero ((total p q h).X i) := by
  intro i hi'
  rw [total_isZero]
  exact ⟨⟨h₂ _ (by omega),h₁ _ (by omega)⟩,h₀ _ (by omega)⟩

/-- 具体的三列构造保持逐项投射性。 -/
theorem total_projective (h₀ : ∀ i, Projective (L₀.X i))
    (h₁ : ∀ i, Projective (L₁.X i)) (h₂ : ∀ i, Projective (L₂.X i)) :
    ∀ i, Projective ((total p q h).X i) := by
  intro i
  let := h₀ i
  let := h₁ (i+1)
  let := h₂ (i+2)
  apply Projective.of_iso (termIso p q h i).symm
  infer_instance

/-- 原来的第零列通过实际的链映射嵌入。 -/
noncomputable def inclusion : L₀ ⟶ total p q h := mappingCone.inr (rectifyingMap p q h)

/-- 在总复形中，第一列的边界映射通过指定的链同伦与零映射同伦。
对由 B 的箭头诱导的列，这恰好就是箭头相容性同伦。 -/
noncomputable def boundaryHomotopy : Homotopy (p ≫ inclusion p q h) 0 := by
  let f := rectifyingMap p q h
  let H : Homotopy (f ≫ mappingCone.inr f) 0 :=
    (Cochain.equivHomotopy _ _).symm ⟨mappingCone.inl f,by simp⟩
  have H' := H.compLeft (mappingCone.inr q)
  have heq : mappingCone.inr q ≫ f = p := mappingCone.inr_desc _ _ _ _
  rw [← Category.assoc,heq,CategoryTheory.Limits.comp_zero] at H'
  exact H'

variable {D : Type*} [Category D] [Preadditive D] [HasBinaryBiproducts D]

/-- 经加性忘却函子作用后的投射性，用于证明
在双模范畴中构造的总复形具有右投射性。 -/
theorem total_projective_after (F : C ⥤ D) [F.Additive]
    (h₀ : ∀ i, Projective (F.obj (L₀.X i)))
    (h₁ : ∀ i, Projective (F.obj (L₁.X i)))
    (h₂ : ∀ i, Projective (F.obj (L₂.X i))) :
    ∀ i, Projective (F.obj ((total p q h).X i)) := by
  intro i
  let := h₀ i
  let := h₁ (i+1)
  let := h₂ (i+2)
  let := preservesBinaryBiproducts_of_preservesBiproducts F
  let e := F.mapIso (termIso p q h i) ≪≫ F.mapBiprod _ _ ≪≫
    biprod.mapIso (F.mapBiprod _ _) (Iso.refl _)
  apply Projective.of_iso e.symm
  infer_instance
end LittleFinitistic.RectificationTotal

end OAI
