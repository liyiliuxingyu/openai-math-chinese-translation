import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Family.LevelIsoFunctor
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LocallyNoetherian.UniversalLevelRigidity
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 表示同构函子的单态射 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.RepresentedIsoMonomorphism

noncomputable section

/-! 在级至少为三时，表示全级结构下极化同构函子的每个实际概形到其局部诺特基概形的结构态射都是单态射。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
universe u

theorem representedPolarizedIsoParameter_mono
    {S : Scheme.{u}} [IsLocallyNoetherian S] {g N : ℕ} {δ : Fin g → ℕ}
    (A B : PolarizationData.PolarizedAbelianWithFullLevel g δ N S) (hN : 3 ≤ N)
    (M : Over S) (e : Family.LevelIsoFunctor.familyLevelIsoFunctor A B ≅ yoneda.obj M) : Mono M.hom := by
  have hM (T : Over S) : Subsingleton (T ⟶ M) := by
    have hL : Subsingleton ((Family.LevelIsoFunctor.familyLevelIsoFunctor A B).obj (.op T)) :=
      LocallyNoetherian.UniversalLevelRigidity.polarizedPullbackIsomorphisms_subsingleton_of_locallyNoetherian A B hN T
    exact (ConcreteCategory.bijective_of_isIso (e.inv.app (.op T))).injective.subsingleton
  constructor
  intro T f g hfg
  let U := Over.mk (f ≫ M.hom)
  let a : U ⟶ M := Over.homMk f rfl
  let b : U ⟶ M := Over.homMk g hfg.symm
  exact congrArg Over.Hom.left (@Subsingleton.elim (U ⟶ M) (hM U) a b)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.RepresentedIsoMonomorphism
