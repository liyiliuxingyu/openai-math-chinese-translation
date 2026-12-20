import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Family.LevelIsoFunctor
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Moduli.IsomorphismTransportEquivalence
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LocallyNoetherian.UniversalLevelRigidity
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 族的保水平结构同构的限制 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.FamilyLevelIsoRestriction

noncomputable section

/-! 满水平结构的刚性使保持全部结构的同构函子与沿任意基映射的限制相容。逐对象的比较同构就是极化族的实际复合同构。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
universe u

def rigidFamilyLevelIsoRestriction
    {S U : Scheme.{u}} [IsLocallyNoetherian S] {g N : ℕ} {δ : Fin g → ℕ}
    (A B : PolarizationData.PolarizedAbelianWithFullLevel g δ N S) (hN : 3 ≤ N) (i : U ⟶ S) :
    Family.LevelIsoFunctor.familyLevelIsoFunctor (A.pullback i) (B.pullback i) ≅ (Over.map i).op ⋙ Family.LevelIsoFunctor.familyLevelIsoFunctor A B :=
  NatIso.ofComponents
    (fun T => (Moduli.Isomorphisms.LevelPreservingIso.transportEquiv (Moduli.Isomorphisms.LevelPreservingIso.pullbackComp A i T.unop.hom)
      (Moduli.Isomorphisms.LevelPreservingIso.pullbackComp B i T.unop.hom)).toIso)
    (by
      intro T V c
      apply ConcreteCategory.hom_ext
      intro e
      have hs : Subsingleton ((Family.LevelIsoFunctor.familyLevelIsoFunctor A B).obj (.op ((Over.map i).obj V.unop))) :=
        LocallyNoetherian.UniversalLevelRigidity.polarizedPullbackIsomorphisms_subsingleton_of_locallyNoetherian A B hN ((Over.map i).obj V.unop)
      exact @Subsingleton.elim _ hs _ _)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.FamilyLevelIsoRestriction
