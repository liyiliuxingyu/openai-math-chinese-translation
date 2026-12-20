import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Finite.Presentations
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Line.Bundles
import Mathlib.AlgebraicGeometry.Modules.Tilde
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 拟凝聚性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-!
定义 HilbertConstruction 线丛的具体局部平凡层是有限表现的，
而且拟凝聚。将其拉回标架转移到 mathlib 所使用的
切片景上的表现中。
-/

open _root_.CategoryTheory Limits _root_.AlgebraicGeometry _root_.TopologicalSpace

universe u

variable {X : Scheme.{u}} (L : Line.Bundles.LineBundle X)

/-- 开子概形上的标架在与之等价的切片景上给出标架。 -/
def Line.Bundles.LineBundle.overFrameIso (U : X.Opens)
    (e : (Scheme.Modules.pullback U.ι).obj L.sheaf ≅ Line.Bundles.structureModule U.toScheme) :
    L.sheaf.over U ≅ SheafOfModules.unit (X.ringCatSheaf.over U) :=
  (Scheme.Modules.overEquiv U).fullyFaithfulFunctor.preimageIso <|
    (Scheme.Modules.overFunctorEquiv U).app L.sheaf ≪≫
    (Scheme.Modules.restrictFunctorIsoPullback U.ι).app L.sheaf ≪≫ e ≪≫
    (Scheme.Modules.restrictUnitIso U.ι).symm ≪≫
    ((Scheme.Modules.overFunctorEquiv U).app (Line.Bundles.structureModule X)).symm

/-- 局部标架给出只有一个生成元且没有关系的实际表现。 -/
def Line.Bundles.LineBundle.localPresentationData : L.sheaf.QuasicoherentData where
  I := X
  X x := (L.locallyTrivial x).choose
  coversTop := by
    rw [Opens.coversTop_iff, IsOpenCover]
    apply top_unique
    intro x _
    exact Opens.mem_iSup.mpr ⟨x, (L.locallyTrivial x).choose_spec.1⟩
  presentation x :=
    (Finite.Presentations.unitFinitePresentation _).ofIsIso
      (L.overFrameIso _ (L.locallyTrivial x).choose_spec.2.some).inv

instance Line.Bundles.LineBundle.localPresentationData_isFinite : L.localPresentationData.IsFinitePresentation where
  isFinite_presentation x := by
    change ((Finite.Presentations.unitFinitePresentation _).ofIsIso
      (L.overFrameIso _ (L.locallyTrivial x).choose_spec.2.some).inv).IsFinite
    infer_instance

/-- 具体的 HilbertConstruction 接口中的每个线丛都是有限表现的。 -/
instance Line.Bundles.LineBundle.isFinitePresentation : L.sheaf.IsFinitePresentation where
  exists_quasicoherentData := ⟨L.localPresentationData, inferInstance⟩

/-- 特别地，线丛满足通常的拟凝聚性条件。 -/
theorem Line.Bundles.LineBundle.isQuasicoherent : L.sheaf.IsQuasicoherent :=
  L.localPresentationData.isQuasicoherent

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
