import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.AlgebraSchemeDiagrams
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.AlgebraSpecTensorNaturality
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 概形张量图表同构 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.SchemeTensorDiagramIso

noncomputable section

/-! 对任一坐标代数图表作张量扩张，所得图表表示相应概形的实际基变换。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u v w

def algebraSchemeTensorDiagramIso (C D : Type u) [CommRing C] [CommRing D] [Algebra C D]
    {J : Type v} [Category.{w} J] (A : Jᵒᵖ ⥤ CommAlgCat.{u} C) :
    AlgebraSchemeDiagrams.algebraSchemeDiagram D (A ⋙ AlgebraTensorFunctor.algebraTensorFunctor C D) ≅
      AlgebraSchemeDiagrams.algebraSchemeDiagram C A ⋙
        Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap C D))) :=
  NatIso.ofComponents (fun i => AlgebraSpecTensorIso.algebraSpecTensorIso C D (A.obj (Opposite.op i)))
    (fun h => AlgebraSpecTensorNaturality.algebraSpecTensorIso_natural (A.map h.op))

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.SchemeTensorDiagramIso
