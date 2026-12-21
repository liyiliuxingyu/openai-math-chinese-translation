import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.FamilyLevelIsoSheaf
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LocallyNoetherian.UniversalLevelRigidity
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.SubsingletonSheafExistence
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 到模型化目标的同构的存在性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ModeledTargetIsoExistence

noncomputable section

/-! 当满水平结构的水平至少为三时，到模型族的完整同构
的局部存在性蕴含整体存在性。源族
和每个检验概形仍可任取。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

variable {S T : Scheme.{0}} [IsLocallyNoetherian S] {g N : ℕ} {δ : Fin g → ℕ}
    (A : PolarizationData.PolarizedAbelianWithFullLevel g δ N S) (f : T ⟶ S)
    (B : PolarizationData.PolarizedAbelianWithFullLevel g δ N T) (hN : 3 ≤ N)

include hN

theorem modeledTargetPolarizedIsomorphisms_subsingleton :
    Subsingleton (Moduli.Isomorphisms.LevelPreservingIso B (A.pullback f)) := by
  let : Subsingleton (Moduli.Isomorphisms.LevelPreservingIso (A.pullback f) (A.pullback f)) :=
    LocallyNoetherian.UniversalLevelRigidity.polarizedPullbackIsomorphisms_subsingleton_of_locallyNoetherian A A hN (Over.mk f)
  refine ⟨fun e q => ?_⟩
  apply Moduli.Isomorphisms.LevelPreservingIso.ext_abelian
  apply (cancel_epi e.abelian.inv).mp
  exact congrArg (fun z : Moduli.Isomorphisms.LevelPreservingIso (A.pullback f) (A.pullback f) => z.abelian.hom)
    (Subsingleton.elim (e.symm.trans e) (e.symm.trans q))

theorem familyLevelIsoFunctor_obj_subsingleton_modeledTarget (V : Over T) :
    Subsingleton ((Family.LevelIsoFunctor.familyLevelIsoFunctor B (A.pullback f)).obj (.op V)) := by
  let : Subsingleton (Moduli.Isomorphisms.LevelPreservingIso (B.pullback V.hom) (A.pullback (V.hom ≫ f))) :=
    modeledTargetPolarizedIsomorphisms_subsingleton A (V.hom ≫ f) (B.pullback V.hom) hN
  exact (Moduli.Isomorphisms.LevelPreservingIso.transportEquiv
    (Moduli.Isomorphisms.LevelPreservingIso.refl (B.pullback V.hom))
    (Moduli.Isomorphisms.LevelPreservingIso.pullbackComp A f V.hom)).injective.subsingleton

/-- 存在性是局部性质，因为对模型化目标，已经构造了同构层，
并证明了满水平结构下的唯一性。 -/
theorem levelIso_nonempty_of_openCover_modeledTarget (C : T.OpenCover)
    (hlocal : ∀ i, Nonempty (Moduli.Isomorphisms.LevelPreservingIso (B.pullback (C.f i))
      ((A.pullback f).pullback (C.f i)))) :
    Nonempty (Moduli.Isomorphisms.LevelPreservingIso B (A.pullback f)) := by
  let P := Family.LevelIsoFunctor.familyLevelIsoFunctor B (A.pullback f)
  let V : C.I₀ → Over T := fun i => Over.mk (C.f i)
  let j : ∀ i, V i ⟶ Over.mk (𝟙 T) := fun i => Over.homMk (C.f i) (Category.comp_id _)
  let R := Sieve.ofArrows V j
  have hR : R ∈ (Scheme.zariskiTopology.over T) (Over.mk (𝟙 T)) := by
    rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
    exact C.mem_grothendieckTopology
  have h : Nonempty (P.obj (.op (Over.mk (𝟙 T)))) := by
    apply SubsingletonSheafExistence.subsingletonSheaf_nonempty_of_cover (Scheme.zariskiTopology.over T) P
      (FamilyLevelIsoSheaf.familyLevelIsoFunctor_isSheaf_modeledTarget A f B)
      (fun V => familyLevelIsoFunctor_obj_subsingleton_modeledTarget A f B hN V.unop) R hR
    intro W c hc
    obtain ⟨i, a, _⟩ := (Sieve.mem_ofArrows_iff V j c).mp hc
    exact (hlocal i).map (P.map a.op)
  obtain ⟨q⟩ := h
  exact ⟨((Moduli.Isomorphisms.LevelPreservingIso.pullbackId B).symm.trans q).trans
    (Moduli.Isomorphisms.LevelPreservingIso.pullbackId (A.pullback f))⟩

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ModeledTargetIsoExistence
