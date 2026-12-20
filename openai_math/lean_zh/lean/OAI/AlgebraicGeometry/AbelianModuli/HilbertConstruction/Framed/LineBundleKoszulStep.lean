import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LineBundle.FrameTensorNaturalIso
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LineBundle.SectionKoszulStep
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 线丛的 Koszul 构造步骤 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Framed.LineBundleKoszulStep

noncomputable section

/-! 在整体标架下，线丛的实际 Koszul 构造步骤作为复形
同构于乘以其坐标的映射的锥。
这里的比较既涉及各项，也涉及微分。 -/
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
universe u
variable {X : Scheme.{u}}

local instance framedKoszulTensorAdditive (L : Line.Bundles.LineBundle X) :
    (LineBundle.TensorEquivalence.lineBundleTensorEquivalence L).functor.Additive :=
  Functor.additive_of_preserves_binary_products _

def globalScalarComplexMap (r : Γ(X, ⊤)) (C : CochainComplex X.Modules ℤ) : C ⟶ C where
  f i := Global.ModuleScalars.globalModuleScalar (C.X i) r
  comm' i j _ := Global.ModuleScalars.globalModuleScalar_natural r (C.d i j)

def lineBundleFrameComplexIso (L : Line.Bundles.LineBundle X) (e : L.sheaf ≅ Line.Bundles.structureModule X)
    (C : CochainComplex X.Modules ℤ) :
    (((LineBundle.TensorEquivalence.lineBundleTensorEquivalence L).functor.mapHomologicalComplex (.up ℤ)).obj C) ≅ C :=
  (NatIso.mapHomologicalComplex (LineBundle.FrameTensorNaturalIso.lineBundleFrameTensorIso L e) (.up ℤ)).app C

theorem lineBundleSectionComplexMap_frame (L : Line.Bundles.LineBundle X)
    (s : Line.Bundles.structureModule X ⟶ L.sheaf) (e : L.sheaf ≅ Line.Bundles.structureModule X)
    (C : CochainComplex X.Modules ℤ) :
    LineBundle.SectionKoszulStep.lineBundleSectionComplexMap L s C ≫ (lineBundleFrameComplexIso L e C).hom =
      globalScalarComplexMap (Frame.Coordinates.structureModuleEndValue X (s ≫ e.hom)) C := by
  apply HomologicalComplex.Hom.ext
  funext i
  exact LineBundle.FrameTensorNaturalIso.lineBundleSectionTensorMap_frame L s e (C.X i)

def framedLineBundleKoszulStepIso (L : Line.Bundles.LineBundle X)
    (s : Line.Bundles.structureModule X ⟶ L.sheaf) (e : L.sheaf ≅ Line.Bundles.structureModule X)
    (C : CochainComplex X.Modules ℤ) :
    LineBundle.SectionKoszulStep.lineBundleSectionKoszulStep L s C ≅
      CochainComplex.mappingCone (globalScalarComplexMap (Frame.Coordinates.structureModuleEndValue X (s ≫ e.hom)) C) :=
  HomologicalComplex.homotopyCofiber.mapArrowIso
    (LineBundle.SectionKoszulStep.lineBundleSectionComplexMap L s C)
    (globalScalarComplexMap (Frame.Coordinates.structureModuleEndValue X (s ≫ e.hom)) C)
    (fun j => ⟨j - 1, by change j - 1 + 1 = j; omega⟩)
    (Arrow.isoMk (Iso.refl C) (lineBundleFrameComplexIso L e C) (by
      exact (Category.id_comp _).trans (lineBundleSectionComplexMap_frame L s e C).symm))

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Framed.LineBundleKoszulStep
