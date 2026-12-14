import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.SectionCounit
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Finite.CoproductSectionIsomorphism
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Quasicoherent.Coproducts
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LineBundle.Quasicoherence
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 模的基所给的同构 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.ModuleBasisIsomorphism

noncomputable section

/-! 一组实际的有限基给出从有限自由结构层模到仿射拟凝聚模的同构。 -/
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme.Modules
universe u

def affineModuleIsoOfBasis
    {X : Scheme.{u}} [IsAffine X] (M : X.Modules) [M.IsQuasicoherent]
    (I : Type u) [Fintype I] (b : Module.Basis I Γ(X, ⊤) Γ(M, ⊤)) :
    (∐ fun _ : I => Line.Bundles.structureModule X) ≅ M := by
  let C : X.Modules := ∐ fun _ : I => Line.Bundles.structureModule X
  have : C.IsQuasicoherent := Quasicoherent.Coproducts.module_quasicoherent_coproduct _
    (fun _ => (Line.Bundles.LineBundle.trivial X).isQuasicoherent)
  let e : (SectionAdjunction.AffineSectionAdjunction.sections X).obj C ≅
      (SectionAdjunction.AffineSectionAdjunction.sections X).obj M :=
    Finite.CoproductSectionIsomorphism.finiteCoproductSectionsIso (fun _ : I => Line.Bundles.structureModule X) ⊤ ≪≫ b.equivFun.symm.toModuleIso
  exact (SectionCounit.AffineSectionAdjunction.counitIso X C).symm ≪≫
    (SectionAdjunction.AffineSectionAdjunction.left X).mapIso e ≪≫ SectionCounit.AffineSectionAdjunction.counitIso X M

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.ModuleBasisIsomorphism
