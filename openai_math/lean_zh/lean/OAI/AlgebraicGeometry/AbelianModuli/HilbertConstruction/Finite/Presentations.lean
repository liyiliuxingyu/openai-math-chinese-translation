import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 表示 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Finite.Presentations

noncomputable section

/-!
结构模的有限表示及其输运。这些结果给出了所需的局部代数，
从而可以将仿射概形上拟凝聚层的接口用于
HilbertConstruction 中的线丛。
-/

open _root_.CategoryTheory Limits

universe u v v' w w'

section Presentation

variable {C : Type w} [Category.{v} C] {J : GrothendieckTopology C}
  (R : Sheaf J RingCat.{u}) [HasSheafify J AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- 结构模是以一个元素为基的自由模。 -/
def freeSingletonUnitIso : SheafOfModules.free (R := R) PUnit.{u + 1} ≅
    SheafOfModules.unit R :=
  coproductUniqueIso (fun _ : PUnit.{u + 1} => SheafOfModules.unit R)

/-- 一个具有一个生成元且无关系的显式表示。 -/
def unitFinitePresentation : (SheafOfModules.unit R).Presentation :=
  SheafOfModules.presentationOfIsCokernelFree
    (0 : SheafOfModules.free (R := R) PEmpty.{u + 1} ⟶
      SheafOfModules.free (R := R) PUnit.{u + 1})
    (freeSingletonUnitIso R).hom zero_comp <|
    CokernelCofork.IsColimit.ofπ _ zero_comp
      (fun g _ => (freeSingletonUnitIso R).inv ≫ g)
      (fun g _ => by simp)
      (fun g _ m hm => by rw [← hm]; simp)

instance unitFinitePresentation_isFinite : (unitFinitePresentation R).IsFinite where
  isFiniteType_generators := ⟨inferInstanceAs (Finite PUnit.{u + 1})⟩
  isFiniteType_relations := ⟨inferInstanceAs (Finite PEmpty.{u + 1})⟩

variable {D : Type w'} [Category.{v'} D] {K : GrothendieckTopology D}
  {S : Sheaf K RingCat.{u}} [HasSheafify K AddCommGrpCat.{u}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- 若输运保持余极限，且带有结构模的比较，则它保持
生成元族和关系族的有限性。 -/
theorem finitePresentation_map {M : SheafOfModules.{u} R}
    (P : M.Presentation) [P.IsFinite]
    (F : SheafOfModules.{u} R ⥤ SheafOfModules.{u} S)
    [PreservesColimitsOfSize.{u, u} F]
    (e : SheafOfModules.unit S ≅ F.obj (SheafOfModules.unit R)) :
    (P.map F e).IsFinite where
  isFiniteType_generators := ⟨by
    rw [SheafOfModules.Presentation.map_generators_I]
    exact SheafOfModules.GeneratingSections.IsFiniteType.finite⟩
  isFiniteType_relations := ⟨by
    rw [SheafOfModules.Presentation.map_relations_I]
    exact SheafOfModules.GeneratingSections.IsFiniteType.finite⟩

end Presentation

variable {C : Type w} [Category.{v} C] [HasBinaryProducts C]
  {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  [HasSheafify J AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ X, HasSheafify (J.over X) AddCommGrpCat.{u}]
  [∀ X, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- 整体有限表示也是局部有限表示。 -/
theorem finitePresentation_quasicoherentData {M : SheafOfModules.{u} R}
    (P : M.Presentation) [P.IsFinite] : P.quasicoherentData.IsFinitePresentation where
  isFinite_presentation X := by
    constructor
    · constructor
      change Finite P.generators.I
      exact SheafOfModules.GeneratingSections.IsFiniteType.finite
    · constructor
      change Finite P.relations.I
      exact SheafOfModules.GeneratingSections.IsFiniteType.finite

/-- 整体有限表示蕴含通常的层论性质。 -/
theorem isFinitePresentation_of_presentation {M : SheafOfModules.{u} R}
    (P : M.Presentation) [P.IsFinite] : M.IsFinitePresentation :=
  ⟨P.quasicoherentData, finitePresentation_quasicoherentData P⟩

theorem unit_isFinitePresentation : (SheafOfModules.unit R).IsFinitePresentation :=
  isFinitePresentation_of_presentation (unitFinitePresentation R)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Finite.Presentations
