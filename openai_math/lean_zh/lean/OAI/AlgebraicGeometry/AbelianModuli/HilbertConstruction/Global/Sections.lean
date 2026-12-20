import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Frame.Coordinates
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 截面 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Global.Sections

noncomputable section

/-! 将整体截面视为实际的模层映射，将标量视为结构模的自同态。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {X : Scheme.{u}}

/-- 相容的截面族由它在整个概形上的取值确定。 -/
def moduleSectionsTopEquiv (L : X.Modules) : L.sections ≃ Γ(L, ⊤) where
  toFun s := s.val (.op ⊤)
  invFun z := PresheafOfModules.sectionsMk
    (fun U => L.presheaf.map (homOfLE (show U.unop ≤ ⊤ from le_top)).op z)
    (fun {U V} h => by
      exact (ConcreteCategory.congr_hom
        (L.presheaf.map_comp (homOfLE (show U.unop ≤ ⊤ from le_top)).op h) z).symm)
  left_inv s := by
    apply Subtype.ext
    funext U
    exact s.property (homOfLE (show U.unop ≤ ⊤ from le_top)).op
  right_inv z := ConcreteCategory.congr_hom (L.presheaf.map_id (.op ⊤)) z

/-- 模层的整体截面就是从结构模出发的态射。 -/
def moduleSectionHomEquiv (L : X.Modules) : (Line.Bundles.structureModule X ⟶ L) ≃ Γ(L, ⊤) :=
  L.unitHomEquiv.trans (moduleSectionsTopEquiv L)

@[simp]
theorem moduleSectionHomEquiv_apply (L : X.Modules) (s : Line.Bundles.structureModule X ⟶ L) :
    moduleSectionHomEquiv L s = s.app ⊤ (1 : Γ(X, ⊤)) := rfl

/-- 结构模自同态对应的标量唯一确定该自同态。 -/
theorem structureModuleEndValue_injective (X : Scheme.{u}) :
    Function.Injective (Frame.Coordinates.structureModuleEndValue X) :=
  (moduleSectionHomEquiv (Line.Bundles.structureModule X)).injective

/-- 每个整体函数都是某个结构模自同态所对应的标量。 -/
theorem structureModuleEndValue_surjective (X : Scheme.{u}) :
    Function.Surjective (Frame.Coordinates.structureModuleEndValue X) :=
  (moduleSectionHomEquiv (Line.Bundles.structureModule X)).surjective

/-- 结构模的自同态环就是整体函数环。 -/
def structureModuleEndRingEquiv (X : Scheme.{u}) : End (Line.Bundles.structureModule X) ≃+* Γ(X, ⊤) :=
  RingEquiv.ofBijective (Frame.Coordinates.structureModuleEndValue X)
    ⟨structureModuleEndValue_injective X, structureModuleEndValue_surjective X⟩

/-- 结构模自同态可逆当且仅当其整体标量是单位。 -/
theorem structureModuleEnd_isIso_iff (a : End (Line.Bundles.structureModule X)) :
    IsIso a ↔ IsUnit (Frame.Coordinates.structureModuleEndValue X a) := by
  rw [← isUnit_iff_isIso]
  constructor
  · exact fun h => h.map (Frame.Coordinates.structureModuleEndValue X)
  · intro h
    have hi := h.map (structureModuleEndRingEquiv X).symm.toRingHom
    exact (congrArg IsUnit ((structureModuleEndRingEquiv X).symm_apply_apply a)).mp hi

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Global.Sections
