import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Finite.PresentationCancellation
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Closed.Families
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 有限个方程 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 有限表示的闭族在环境空间的每个仿射坐标开集上都可用有限个方程定义。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

theorem ClosedFamily.FiniteEquations.finitePresentation_surjective_kernel_fg
    {R A : Type u} [CommRing R] [CommRing A] (f : R →+* A)
    (hf : f.FinitePresentation) (hs : Function.Surjective f) : (RingHom.ker f).FG := by
  let : Algebra R A := f.toAlgebra
  let : Algebra.FinitePresentation R A := hf
  exact Algebra.FinitePresentation.ker_fG_of_surjective (IsScalarTower.toAlgHom R R A) hs

theorem ClosedFamily.FiniteEquations.closedImmersion_finitePresentation_ideal_fg
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsClosedImmersion f]
    [LocallyOfFinitePresentation f] (U : Y.affineOpens) : (f.ker.ideal U).FG := by
  rw [Scheme.Hom.ker_apply]
  apply ClosedFamily.FiniteEquations.finitePresentation_surjective_kernel_fg
  · rw [Scheme.Hom.app_eq_appLE]
    exact f.finitePresentation_appLE U.2 (U.2.preimage f) le_rfl
  · exact f.app_surjective U.1 U.2

theorem Closed.Families.FlatClosedFamily.inclusion_locallyFinitePresentation
    {S : Scheme.{u}} {P : Over S} [LocallyOfFiniteType P.hom]
    (F : Closed.Families.FlatClosedFamily P) : LocallyOfFinitePresentation F.inclusion.left :=
  Finite.PresentationCancellation.locallyFinitePresentation_of_comp_of_locallyFiniteType
    F.locallyFinitePresentation inferInstance

theorem Closed.Families.FlatClosedFamily.ideal_fg
    {S : Scheme.{u}} {P : Over S} [LocallyOfFiniteType P.hom]
    (F : Closed.Families.FlatClosedFamily P) (U : P.left.affineOpens) : (F.ideal.ideal U).FG := by
  let : LocallyOfFinitePresentation F.ideal.subschemeι :=
    F.inclusion_locallyFinitePresentation
  have h := ClosedFamily.FiniteEquations.closedImmersion_finitePresentation_ideal_fg F.ideal.subschemeι U
  rwa [F.ideal.ker_subschemeι] at h

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
