import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ProjectiveQuasiIsoLift
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 投射模型的比较 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Bounded.ProjectiveModelComparison

noncomputable section

/-! 非负次数上链复形的有界投射模型之间存在实际的比较映射，
使相关图表在同伦意义下与拟同构交换。 -/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.HomologicalComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]

theorem boundedProjective_exists_lift
    {K L M : CochainComplex C ℕ} [∀ i, Projective (K.X i)]
    (N : ℕ) (hN : ∀ i, N ≤ i → IsZero (K.X i))
    (p : L ⟶ M) [QuasiIso p] (f : K ⟶ M) :
    ∃ g : K ⟶ L, Nonempty (Homotopy (g ≫ p) f) := by
  let e := ComplexShape.embeddingUpNat
  have : _root_.CochainComplex.IsStrictlyLE (K.extend e) (N : ℤ) := by
    apply (_root_.CochainComplex.isStrictlyLE_iff _ _).mpr
    intro i hi
    have hi₀ : 0 ≤ i := by omega
    have hi' : e.f i.toNat = i := Int.toNat_of_nonneg hi₀
    exact (hN i.toNat (by omega)).of_iso (K.extendXIso e hi')
  have : ProjectiveBasic.CochainComplex.IsKProjective (K.extend e) :=
    ProjectiveBasic.CochainComplex.isKProjective_of_projective _ (N : ℤ)
  obtain ⟨g, ⟨hg⟩⟩ := ProjectiveBasic.CochainComplex.IsKProjective.exists_lift_through_quasiIso
    (extendMap p e) (extendMap f e)
  obtain ⟨g', hg'⟩ := (e.extendFunctor C).map_surjective g
  refine ⟨g', ⟨Homotopy.ofExtend (e := e) ?_⟩⟩
  simpa only [extendMap_comp, show extendMap g' e = g from hg'] using hg

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Bounded.ProjectiveModelComparison
